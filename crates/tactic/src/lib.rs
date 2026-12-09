//! The tactics that discharge gentzen theorems, one module each.

pub mod bv_decide;
#[cfg(feature = "concurrency")]
pub mod concurrency;
pub mod contract;
pub mod decide;
pub mod induction;
pub mod plausible;
