//! Specs, theorems, tactics and verdicts shared by every gentzen tactic.

mod forall;
mod report;
mod spec;
mod theorem;
mod threads;

use std::{fmt::Debug, hash::Hash};

pub use forall::{Arbitrary, Claim, FnTactic, Forall, Inputs, Outcome, Rejected, assume, forall};
pub use report::run_theorem;
pub use spec::{Spec, Step};
pub use theorem::{Judged, Predicate, Theorem};
pub use threads::{ThreadTactic, Threads, threads};

/// What `#[derive(gentzen::Arbitrary)]` expands to, so consumers depend on gentzen alone.
#[doc(hidden)]
pub mod __private {
    pub use crate::report::panic_message;
    pub use bolero_generator::{Driver, TypeGenerator, produce};
    #[cfg(kani)]
    pub use kani;

    /// Keeps its input only under Kani; the `cfg` is checked here, not in the consumer's crate.
    #[cfg(kani)]
    #[macro_export]
    #[doc(hidden)]
    macro_rules! __if_kani {
        ($($item:tt)*) => { $($item)* };
    }
    #[cfg(not(kani))]
    #[macro_export]
    #[doc(hidden)]
    macro_rules! __if_kani {
        ($($item:tt)*) => {};
    }
    pub use crate::__if_kani as if_kani;
}

/// Bounds a model state needs so tactics can clone, hash and print it.
/// Soundness: `Eq` must compare every field that affects behavior, and actions must be pure.
pub trait State: Clone + Eq + Hash + Debug + 'static {}

impl<T: Clone + Eq + Hash + Debug + 'static> State for T {}

/// Action result: `()` or `Ok` means it ran, `Err` means it is not enabled in that state.
pub trait Enabled {
    fn enabled(self) -> bool;
}

impl Enabled for () {
    fn enabled(self) -> bool {
        true
    }
}

impl<T, E> Enabled for Result<T, E> {
    fn enabled(self) -> bool {
        self.is_ok()
    }
}

/// A decision procedure that discharges one theorem of a spec. Tactics are trusted, not re-checked.
pub trait Tactic<S> {
    fn name(&self) -> &'static str;
    /// What a verdict of this tactic relies on beyond the spec, shown in the report.
    fn trusts(&self) -> &'static str;
    fn check(&self, spec: &Spec<S>, theorem: &Theorem<S>) -> Verdict<S>;
}

/// What a tactic established about one theorem.
#[derive(Debug)]
pub enum Verdict<S> {
    /// Every state reachable with the listed arguments holds; a model check, not a proof
    /// for all values.
    Checked {
        states: usize,
    },
    /// Every state within `depth` actions holds; the user accepted this bound explicitly.
    Bounded {
        states: usize,
        depth: usize,
    },
    /// The claim holds on every one of its finitely many inputs: a proof by exhaustion.
    Exhausted {
        inputs: usize,
    },
    /// Every schedule of a thread theorem's body holds; a model check of that one body.
    Interleaved {
        executions: usize,
    },
    /// Random inputs found no counterexample; evidence, not proof.
    Sampled {
        runs: usize,
    },
    /// The tactic ran out of budget (states searched, or random walks) before a verdict.
    Inconclusive {
        states: usize,
    },
    /// Shortest known path from `init` to a state that breaks the theorem.
    Refuted {
        trace: Vec<(String, S)>,
    },
    /// A `reachable` theorem holds: the path from `init` to a step that satisfies it.
    Reached {
        trace: Vec<(String, S)>,
    },
    /// A `reachable` theorem: every reachable step was searched and none satisfies it.
    Unreachable {
        states: usize,
    },
    Sorry {
        reason: String,
    },
}
