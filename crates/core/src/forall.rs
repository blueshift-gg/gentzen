//! `forall`: theorems about functions, where the arguments are the universally quantified
//! variables.

use std::{fmt::Debug, marker::PhantomData, panic::RefUnwindSafe};

use bolero_generator::{TypeValueGenerator, ValueGenerator};

use crate::Verdict;

/// A type tactics can generate: randomly (bolero) and, under `cargo kani`, symbolically.
#[cfg(not(kani))]
pub trait Arbitrary:
    bolero_generator::TypeGenerator + Clone + Debug + RefUnwindSafe + 'static
{
}
#[cfg(not(kani))]
impl<T: bolero_generator::TypeGenerator + Clone + Debug + RefUnwindSafe + 'static> Arbitrary for T {}
#[cfg(kani)]
pub trait Arbitrary:
    bolero_generator::TypeGenerator + kani::Arbitrary + Clone + Debug + RefUnwindSafe + 'static
{
}
#[cfg(kani)]
impl<T: bolero_generator::TypeGenerator + kani::Arbitrary + Clone + Debug + RefUnwindSafe + 'static>
    Arbitrary for T
{
}

/// Marker payload that `assume(false)` unwinds with; tactics skip the input instead of failing.
#[derive(Debug)]
pub struct Rejected;

/// Restricts the theorem to inputs where `cond` holds, like a precondition.
pub fn assume(cond: bool) {
    #[cfg(kani)]
    kani::assume(cond);
    // resume_unwind skips the panic hook, so rejected inputs print nothing.
    #[cfg(not(kani))]
    if !cond {
        std::panic::resume_unwind(Box::new(Rejected));
    }
}

/// Claim body: `bool`, or `()` where a panic (`assert!`) refutes it.
pub trait Outcome {
    fn holds(self) -> bool;
}
impl Outcome for bool {
    fn holds(self) -> bool {
        self
    }
}
impl Outcome for () {
    fn holds(self) -> bool {
        true
    }
}

/// Any `Fn(A, B, ..) -> bool | ()`, called with its arguments packed as a tuple.
#[diagnostic::on_unimplemented(
    message = "`{Self}` is not a gentzen claim",
    note = "a claim is a fn or closure with 1 to 8 `Arbitrary` arguments returning `bool` or `()`"
)]
pub trait Claim<Args> {
    fn holds(&self, args: Args) -> bool;
}

macro_rules! claim_for_arity {
    ($($arg:ident),+) => {
        impl<F, R, $($arg),+> Claim<($($arg,)+)> for F
        where
            F: Fn($($arg),+) -> R,
            R: Outcome,
        {
            #[allow(non_snake_case)]
            fn holds(&self, ($($arg,)+): ($($arg,)+)) -> bool {
                self($($arg),+).holds()
            }
        }
    };
}
claim_for_arity!(A);
claim_for_arity!(A, B);
claim_for_arity!(A, B, C);
claim_for_arity!(A, B, C, D);
claim_for_arity!(A, B, C, D, E);
claim_for_arity!(A, B, C, D, E, G);
claim_for_arity!(A, B, C, D, E, G, H);
claim_for_arity!(A, B, C, D, E, G, H, I);

/// A tactic for function theorems; it panics with the failing input on refutation.
pub trait FnTactic {
    fn name(&self) -> &'static str;
    /// What a verdict of this tactic relies on beyond the claim, shown in the report.
    fn trusts(&self) -> &'static str;
    /// `inputs` yields the arguments; `#[range(..)]` narrows it, else it is every value of `A`.
    fn check<A: Arbitrary, C: Claim<A>, G: Inputs<A>>(&self, claim: &C, inputs: &G) -> Verdict<A>;
}

/// A generator of claim arguments; ranges and tuples of them qualify.
pub trait Inputs<A>: ValueGenerator<Output = A> + RefUnwindSafe {}
impl<A, G: ValueGenerator<Output = A> + RefUnwindSafe> Inputs<A> for G {}

#[derive(Debug)]
#[must_use = "a theorem is not checked until `.by(tactic)`"]
pub struct Forall<A, C, G = TypeValueGenerator<A>> {
    claim: C,
    // Kani draws symbolic inputs; only sampling tactics read this.
    #[cfg_attr(kani, allow(dead_code))]
    inputs: G,
    args: PhantomData<fn(A)>,
}

/// States a theorem over every value of the claim's arguments.
pub fn forall<A: Arbitrary, C: Claim<A>>(claim: C) -> Forall<A, C> {
    Forall {
        claim,
        inputs: bolero_generator::produce::<A>(),
        args: PhantomData,
    }
}

impl<A: Arbitrary, C: Claim<A>, G: Inputs<A>> Forall<A, C, G> {
    /// Samples arguments from `inputs` instead of every value; the claim must still `assume`
    /// the same bounds, since Kani ignores generators.
    pub fn inputs<H: Inputs<A>>(self, inputs: H) -> Forall<A, C, H> {
        Forall {
            claim: self.claim,
            inputs,
            args: PhantomData,
        }
    }

    /// Discharges the theorem; under `cargo kani` every tactic becomes a symbolic proof.
    pub fn by(self, tactic: impl FnTactic) {
        #[cfg(kani)]
        {
            let _ = tactic;
            assert!(self.claim.holds(kani::any::<A>()), "theorem refuted");
            // UNSATISFIABLE here means `assume` excluded every input: the proof is vacuous.
            kani::cover!(true, "assume admits at least one input");
        }
        #[cfg(not(kani))]
        discharge::<A, C>(tactic.name(), tactic.trusts(), || {
            tactic.check(&self.claim, &self.inputs)
        });
    }

    /// Checks the claim on every input `each` yields: a proof when `each` covers every argument's
    /// domain, as the `exhaust` tactic's product of `#[gentzen::range]`s does.
    #[cfg(not(kani))]
    pub fn exhaust(self, each: impl Iterator<Item = A>) {
        discharge::<A, C>("exhaust", EXHAUST_TRUSTS, || {
            let mut inputs = 0;
            for args in each {
                // Formatted only on refutation: domains run to ~10^8 inputs (Falcon's q² pairs).
                let kept = args.clone();
                match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    self.claim.holds(args)
                })) {
                    Ok(true) => inputs += 1,
                    Ok(false) => panic!("theorem refuted at {kept:?}"),
                    Err(payload) if payload.is::<Rejected>() => {}
                    Err(payload) => std::panic::resume_unwind(payload),
                }
            }
            // A precondition that rejects everything would otherwise pass vacuously.
            assert!(inputs > 0, "no input was accepted");
            Verdict::Exhausted { inputs }
        });
    }
}

/// The refuting call as a test to paste: input `(1, 10001)` of `package/module::fee` reads
/// `assert!(fee(1, 10001))`. A claim returning `()` drops the `assert!`.
#[cfg(not(kani))]
fn regression(name: &str, input: &str) -> String {
    let function = name.rsplit("::").next().unwrap_or(name);
    // A tuple's `Debug`: `(a, b)`, or `(a,)` for one argument.
    let args = input
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'));
    let args = args.map_or(input, |args| args.strip_suffix(',').unwrap_or(args));
    format!("regression test: `assert!({function}({args}))`")
}

/// What an `exhaust` proof relies on beyond the claim.
#[cfg(not(kani))]
const EXHAUST_TRUSTS: &str = "the enumeration of every `#[gentzen::range]`";

/// Runs one tactic and records its verdict; a refutation is recorded before the panic fails the
/// test.
#[cfg(not(kani))]
pub(crate) fn discharge<A: Debug, C>(
    tactic: &str,
    trusts: &str,
    check: impl FnOnce() -> Verdict<A>,
) {
    let name = crate::report::test_name().unwrap_or_else(|| std::any::type_name::<C>().to_owned());
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(check)) {
        Ok(verdict) => {
            if let Some(failure) = verdict.report(&name, tactic, trusts) {
                panic!("{failure}");
            }
        }
        Err(payload) => {
            let message = crate::report::panic_message(&*payload);
            // Only a tactic's refutation message is a counterexample; other panics are errors.
            let status = if message.contains("theorem refuted") {
                "refuted"
            } else {
                "error"
            };
            let detail = match message.split_once("theorem refuted at ") {
                Some((_, input)) => format!("{message}; {}", regression(&name, input)),
                None => message.to_owned(),
            };
            crate::report::record(status, &name, tactic, &detail);
            std::panic::resume_unwind(payload);
        }
    }
}
