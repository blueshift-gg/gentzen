//! `induction`: every theorem holds at `init`, and any step from a state where all hold keeps
//! them, like Apalache's `--init=IndInv` check. `cargo kani --tests` proves; `cargo test` samples.

use std::fmt::{self, Debug};
#[cfg(not(kani))]
use std::marker::PhantomData;

use gentzen_core::{Arbitrary, Enabled, State};
#[cfg(not(kani))]
use gentzen_core::{Spec, Tactic, Theorem, Verdict};

#[derive(Debug, Clone, Copy)]
pub struct Induction;

pub fn induction() -> Induction {
    Induction
}

/// A state machine stated for `by = induction`: one `step` over any action of type `A`.
/// Kani gets only plain closures: a `Spec`'s labels and `Vec`s make its proofs take minutes.
#[must_use = "an inductive theorem is not checked until `.by(induction())`"]
pub struct Inductive<S, A> {
    #[cfg(not(kani))]
    spec: Spec<S>,
    #[cfg(not(kani))]
    action: PhantomData<fn(A)>,
    #[cfg(kani)]
    init: S,
    /// The step; `false` where it is not enabled.
    #[cfg(kani)]
    step: Box<dyn Fn(&mut S, A) -> bool>,
    /// All theorems in one closure, built as they are added, so Kani unrolls no loop.
    #[cfg(kani)]
    all: Box<dyn Fn(&S) -> bool>,
    /// Asserts each theorem at its own site, so Kani names which one failed.
    #[cfg(kani)]
    each: Box<dyn Fn(&S, Phase)>,
    #[cfg(kani)]
    count: usize,
}

impl<S, A> Debug for Inductive<S, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Inductive").finish_non_exhaustive()
    }
}

/// Starts an inductive theorem from `init`; a step returning `Err` is not enabled.
pub fn inductive<S, A, R>(init: S, step: impl Fn(&mut S, A) -> R + 'static) -> Inductive<S, A>
where
    S: State + Arbitrary,
    A: Arbitrary,
    R: Enabled + 'static,
{
    Inductive {
        #[cfg(not(kani))]
        spec: Spec::new(init).action_any("step", step),
        #[cfg(not(kani))]
        action: PhantomData,
        #[cfg(kani)]
        init,
        #[cfg(kani)]
        step: Box::new(move |state, action| step(state, action).enabled()),
        #[cfg(kani)]
        all: Box::new(|_| true),
        #[cfg(kani)]
        each: Box::new(|_, _| {}),
        #[cfg(kani)]
        count: 0,
    }
}

impl<S: State + Arbitrary, A: Arbitrary> Inductive<S, A> {
    /// States a property of every reachable state; induction assumes all of them together.
    pub fn theorem(mut self, name: &str, holds: impl Fn(&S) -> bool + 'static) -> Self {
        #[cfg(not(kani))]
        {
            self.spec = self.spec.theorem(name, holds);
        }
        #[cfg(kani)]
        {
            let _ = name;
            let holds = std::rc::Rc::new(holds);
            let (before, all) = (self.all, std::rc::Rc::clone(&holds));
            self.all = Box::new(move |state| before(state) && all(state));
            let (before, nth) = (self.each, self.count);
            self.each = Box::new(move |state, phase| {
                before(state, phase);
                assert_nth(nth, phase, holds(state));
            });
            self.count += 1;
        }
        self
    }

    /// Checks the theorems; `#[gentzen::theorem(by = induction)]` calls it.
    pub fn by(self, _: Induction) {
        // A failing step state is a counterexample to induction; it need not be reachable.
        #[cfg(kani)]
        {
            use gentzen_core::__private::kani;
            // Must match cargo-gentzen's `NO_THEOREM`.
            assert!(self.count > 0, "an `Inductive` states no theorem");
            (self.each)(&self.init, Phase::Init);
            let mut state: S = kani::any();
            kani::assume((self.all)(&state));
            if (self.step)(&mut state, kani::any()) {
                // Must match `KANI_COVER`: unsatisfied, no step was ever checked.
                kani::cover!(true, "assume admits at least one input");
                (self.each)(&state, Phase::Step);
            }
        }
        // Random walks from `init` stay inside reachable states, so no sample is rejected.
        #[cfg(not(kani))]
        self.spec.by(Sampled).run();
    }
}

#[cfg(kani)]
#[derive(Clone, Copy, PartialEq)]
enum Phase {
    Init,
    Step,
}

/// Kani shows only literal messages, so each theorem number gets its own assertion.
/// cargo-gentzen's `AT_INIT` must match "fails at init".
#[cfg(kani)]
fn assert_nth(nth: usize, phase: Phase, holds: bool) {
    // Written out: Kani prints a `concat!` message unexpanded.
    match (nth, phase) {
        (0, Phase::Init) => assert!(holds, "theorem 1 fails at init"),
        (1, Phase::Init) => assert!(holds, "theorem 2 fails at init"),
        (2, Phase::Init) => assert!(holds, "theorem 3 fails at init"),
        (3, Phase::Init) => assert!(holds, "theorem 4 fails at init"),
        (4, Phase::Init) => assert!(holds, "theorem 5 fails at init"),
        (5, Phase::Init) => assert!(holds, "theorem 6 fails at init"),
        (6, Phase::Init) => assert!(holds, "theorem 7 fails at init"),
        (7, Phase::Init) => assert!(holds, "theorem 8 fails at init"),
        (_, Phase::Init) => assert!(holds, "a theorem after the 8th fails at init"),
        (0, Phase::Step) => assert!(holds, "theorem 1 is not inductive"),
        (1, Phase::Step) => assert!(holds, "theorem 2 is not inductive"),
        (2, Phase::Step) => assert!(holds, "theorem 3 is not inductive"),
        (3, Phase::Step) => assert!(holds, "theorem 4 is not inductive"),
        (4, Phase::Step) => assert!(holds, "theorem 5 is not inductive"),
        (5, Phase::Step) => assert!(holds, "theorem 6 is not inductive"),
        (6, Phase::Step) => assert!(holds, "theorem 7 is not inductive"),
        (7, Phase::Step) => assert!(holds, "theorem 8 is not inductive"),
        (_, Phase::Step) => assert!(holds, "a theorem after the 8th is not inductive"),
    }
}

/// The sampled half of `induction`: `plausible`'s walks, reported under `induction`.
#[cfg(not(kani))]
struct Sampled;

#[cfg(not(kani))]
impl<S: State> Tactic<S> for Sampled {
    fn name(&self) -> &'static str {
        "induction"
    }

    fn trusts(&self) -> &'static str {
        Tactic::<S>::trusts(&gentzen_plausible::plausible())
    }

    fn check(&self, spec: &Spec<S>, theorem: &Theorem<S>) -> Verdict<S> {
        Tactic::check(&gentzen_plausible::plausible(), spec, theorem)
    }
}
