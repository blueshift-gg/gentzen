//! The tactics that discharge gentzen theorems, one module each.

#[cfg(feature = "concurrency")]
pub mod concurrency;
pub mod decide;
pub mod induction;
pub mod plausible;
