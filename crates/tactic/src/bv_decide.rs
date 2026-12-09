//! `bv_decide`: symbolic proof via Kani.
//! Under `cargo test` it samples randomly; `cargo kani --tests` proves.

use gentzen_core::{Arbitrary, Claim, FnTactic, Inputs, Verdict};

use crate::plausible::plausible;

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

    fn check<A: Arbitrary, C: Claim<A>, G: Inputs<A>>(&self, claim: &C, inputs: &G) -> Verdict<A> {
        FnTactic::check(&plausible(), claim, inputs)
    }
}
