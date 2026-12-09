//! gentzen: state theorems about your types, discharge them with tactics.

pub use gentzen_core::*;
#[cfg(feature = "concurrency")]
pub use gentzen_tactic::concurrency;
pub use gentzen_tactic::decide::{Decide, decide};
pub use gentzen_tactic::induction::{Induction, Inductive, induction, inductive};
// `laws` is both this attribute and the module below: macros and modules are separate namespaces.
pub use gentzen_macros::{Arbitrary, contract, invariants, laws, range, theorem};
pub use gentzen_tactic::plausible::{Fuzz, Plausible, fuzz, plausible};

pub mod laws;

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

    fn check<A: Arbitrary, C: Claim<A>, G: Inputs<A>>(&self, claim: &C, inputs: &G) -> Verdict<A> {
        FnTactic::check(&plausible(), claim, inputs)
    }
}

/// The tactic of `#[gentzen::contract]`: Kani proves the contract; `cargo test` samples it.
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
