//! Alpenglow's Votor notarization safety, ported from alpenglow-prover (`Votor.lean`,
//! `Proof.lean`). Lean proves these for every network; here `plausible` samples random ones, and
//! `decide` checks every vote order in one fixed network.

mod proof;
mod voting;
mod votor;
