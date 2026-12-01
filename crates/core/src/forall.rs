//! `forall`: theorems about functions, where the arguments are the universally quantified variables.

use std::fmt::Debug;
use std::marker::PhantomData;
use std::panic::RefUnwindSafe;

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
    fn check<A: Arbitrary, C: Claim<A>>(&self, claim: &C) -> Verdict<A>;
}

#[derive(Debug)]
#[must_use = "a theorem is not checked until `.by(tactic)`"]
pub struct Forall<A, C> {
    claim: C,
    args: PhantomData<fn(A)>,
}

/// States a theorem over every value of the claim's arguments.
pub fn forall<A: Arbitrary, C: Claim<A>>(claim: C) -> Forall<A, C> {
    Forall {
        claim,
        args: PhantomData,
    }
}

impl<A: Arbitrary, C: Claim<A>> Forall<A, C> {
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
        {
            let name =
                crate::report::test_name().unwrap_or_else(|| std::any::type_name::<C>().to_owned());
            // Function tactics panic on refutation; record it before the panic fails the test.
            let checked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                tactic.check(&self.claim)
            }));
            match checked {
                Ok(verdict) => {
                    if let Some(failure) = verdict.report(&name, tactic.name(), tactic.trusts()) {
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
                    crate::report::record(status, &name, &format!("{}: {message}", tactic.name()));
                    std::panic::resume_unwind(payload);
                }
            }
        }
    }
}
