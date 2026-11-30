//! `plausible`: random inputs with shrinking, like Lean's `plausible`. Evidence, never proof.

use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

use gentzen_core::{Arbitrary, Claim, FnTactic, Rejected, Verdict};

#[derive(Debug, Clone)]
pub struct Plausible {
    runs: usize,
}

pub fn plausible() -> Plausible {
    Plausible { runs: 1_000 }
}

impl Plausible {
    pub fn runs(mut self, runs: usize) -> Self {
        self.runs = runs;
        self
    }
}

#[derive(Default)]
struct Tally {
    accepted: AtomicUsize,
    refuted: AtomicBool,
}

impl FnTactic for Plausible {
    fn name(&self) -> &'static str {
        "plausible"
    }

    fn check<A: Arbitrary, C: Claim<A>>(&self, claim: &C) -> Verdict<A> {
        let tally = Tally::default();
        if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
            sample(self.runs, &AssertUnwindSafe(claim), &tally)
        })) {
            // Only a failing claim is a refutation; anything else is a bolero failure.
            if tally.refuted.load(Ordering::Relaxed) {
                panic!("theorem refuted by plausible; shrunk input printed above");
            }
            resume_unwind(payload);
        }
        let accepted = tally.accepted.into_inner();
        // A precondition that rejects everything would otherwise pass vacuously.
        assert!(
            accepted > 0,
            "no generated input was accepted ({} requested)",
            self.runs
        );
        Verdict::Sampled { runs: accepted }
    }
}

// Separate fn because `bolero::check!()` may `return;` early.
fn sample<A: Arbitrary, C: Claim<A>>(runs: usize, claim: &AssertUnwindSafe<&C>, tally: &Tally) {
    bolero::check!()
        .with_type::<A>()
        .with_iterations(runs)
        .cloned()
        .for_each(
            |args: A| match catch_unwind(AssertUnwindSafe(|| claim.holds(args))) {
                Ok(true) => {
                    tally.accepted.fetch_add(1, Ordering::Relaxed);
                }
                Ok(false) => {
                    tally.refuted.store(true, Ordering::Relaxed);
                    panic!("claim returned false");
                }
                Err(payload) if payload.is::<Rejected>() => {}
                Err(payload) => {
                    tally.refuted.store(true, Ordering::Relaxed);
                    resume_unwind(payload);
                }
            },
        );
}
