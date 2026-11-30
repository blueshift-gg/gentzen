//! gentzen: state theorems about your types, discharge them with tactics.

pub use gentzen_core::*;
pub use gentzen_decide::{Decide, decide};
pub use gentzen_macros::theorem;
pub use gentzen_plausible::{Plausible, plausible};

/// Starts a spec from `init`; theorems without `.by()` use `decide()`.
pub fn check<S: State>(init: S) -> Spec<S> {
    Spec::new(init, decide())
}

/// Symbolic proof via Kani. Under `cargo test` it samples randomly; `cargo kani --tests` proves.
#[derive(Debug, Clone, Copy)]
pub struct BvDecide;

pub fn bv_decide() -> BvDecide {
    BvDecide
}

impl FnTactic for BvDecide {
    fn name(&self) -> &'static str {
        "bv_decide sampled; `cargo gentzen` proves it with Kani"
    }

    fn check<A: Arbitrary, C: Claim<A>>(&self, claim: &C) -> Verdict<A> {
        plausible().check(claim)
    }
}
