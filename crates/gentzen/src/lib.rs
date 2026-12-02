//! gentzen: state theorems about your types, discharge them with tactics.

pub use gentzen_core::*;
pub use gentzen_decide::{Decide, decide};
pub use gentzen_induction::{Induction, Inductive, induction, inductive};
pub use gentzen_macros::{Arbitrary, theorem};
pub use gentzen_plausible::{Plausible, plausible};

/// Starts a spec from `init`; `#[gentzen::theorem(by = ..)]` names its tactic.
pub fn spec<S: State>(init: S) -> Spec<S> {
    Spec::new(init)
}

/// Symbolic proof via Kani. Under `cargo test` it samples randomly; `cargo kani --tests` proves.
#[derive(Debug, Clone, Copy)]
pub struct BvDecide;

pub fn bv_decide() -> BvDecide {
    BvDecide
}

impl FnTactic for BvDecide {
    fn name(&self) -> &'static str {
        "bv_decide"
    }

    // This is only the sampled run; cargo-gentzen labels the Kani proof as trusting Kani and CBMC.
    fn trusts(&self) -> &'static str {
        FnTactic::trusts(&plausible())
    }

    fn check<A: Arbitrary, C: Claim<A>>(&self, claim: &C) -> Verdict<A> {
        FnTactic::check(&plausible(), claim)
    }
}
