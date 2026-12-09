//! The tactic of `#[gentzen::contract]`: Kani proves the contract; `cargo test` samples it.

use gentzen_core::{Arbitrary, Claim, FnTactic, Inputs, Verdict};

use crate::plausible::plausible;

#[derive(Debug, Clone, Copy)]
pub struct Contract;

pub fn contract() -> Contract {
    Contract
}

impl FnTactic for Contract {
    fn name(&self) -> &'static str {
        "contract"
    }

    fn trusts(&self) -> &'static str {
        FnTactic::trusts(&plausible())
    }

    fn check<A: Arbitrary, C: Claim<A>, G: Inputs<A>>(&self, claim: &C, inputs: &G) -> Verdict<A> {
        FnTactic::check(&plausible(), claim, inputs)
    }
}
