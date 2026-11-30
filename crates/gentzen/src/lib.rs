//! gentzen: state theorems about your types, discharge them with tactics.

pub use gentzen_core::*;
pub use gentzen_decide::{Decide, decide};

/// Starts a spec from `init`; theorems without `.by()` use `decide()`.
pub fn check<S: State>(init: S) -> Spec<S> {
    Spec::new(init, decide())
}
