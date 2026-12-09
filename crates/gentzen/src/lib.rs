//! gentzen: state theorems about your types, discharge them with tactics.

pub use gentzen_core::*;
#[cfg(feature = "concurrency")]
pub use gentzen_tactic::concurrency;
pub use gentzen_tactic::bv_decide::{BvDecide, bv_decide};
pub use gentzen_tactic::contract::{Contract, contract};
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

