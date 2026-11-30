//! Specs, theorems, tactics and verdicts shared by every gentzen tactic.

mod forall;

use std::fmt::{self, Debug};
use std::hash::Hash;

pub use forall::{Arbitrary, Claim, FnTactic, Forall, Outcome, Rejected, assume, forall};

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
    fn check(&self, spec: &Spec<S>, theorem: &Theorem<S>) -> Verdict<S>;
}

/// What a tactic established. Only `Proved` covers every reachable state.
#[derive(Debug)]
pub enum Verdict<S> {
    Proved { states: usize },
    /// Every state within `depth` actions holds; the user accepted this bound explicitly.
    Bounded { states: usize, depth: usize },
    /// Random inputs found no counterexample; evidence, not proof.
    Sampled { runs: usize },
    /// The search ran out of budget before covering every state.
    Inconclusive { states: usize },
    /// Shortest known path from `init` to a state that breaks the theorem.
    Refuted { trace: Vec<(String, S)> },
    Sorry { reason: String },
}

enum Proof<S> {
    Default,
    By(Box<dyn Tactic<S>>),
    Sorry(String),
}

pub struct Theorem<S> {
    name: String,
    holds: Box<dyn Fn(&S) -> bool>,
    proof: Proof<S>,
}

impl<S> Theorem<S> {
    pub fn holds(&self, state: &S) -> bool {
        (self.holds)(state)
    }
}

impl<S> Debug for Theorem<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Theorem").field("name", &self.name).finish_non_exhaustive()
    }
}

type Successors<S> = Box<dyn Fn(&S, &mut Vec<(String, S)>)>;

pub struct Spec<S> {
    init: S,
    actions: Vec<Successors<S>>,
    theorems: Vec<Theorem<S>>,
    default_tactic: Box<dyn Tactic<S>>,
}

impl<S: Debug> Debug for Spec<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Spec")
            .field("init", &self.init)
            .field("theorems", &self.theorems)
            .finish_non_exhaustive()
    }
}

impl<S: State> Spec<S> {
    pub fn new(init: S, default_tactic: impl Tactic<S> + 'static) -> Self {
        Self { init, actions: Vec::new(), theorems: Vec::new(), default_tactic: Box::new(default_tactic) }
    }

    pub fn init(&self) -> &S {
        &self.init
    }

    /// Pushes every enabled `(label, next_state)` reachable from `state` in one action.
    pub fn successors(&self, state: &S, out: &mut Vec<(String, S)>) {
        for action in &self.actions {
            action(state, out);
        }
    }

    /// Adds an action tried with every value of `domain`; it may mutate a clone of the state.
    pub fn action<A, R>(
        mut self,
        name: &str,
        domain: impl IntoIterator<Item = A>,
        f: impl Fn(&mut S, A) -> R + 'static,
    ) -> Self
    where
        A: Clone + Debug + 'static,
        R: Enabled,
    {
        let name = name.to_owned();
        let domain: Vec<A> = domain.into_iter().collect();
        self.actions.push(Box::new(move |state, out| {
            for arg in &domain {
                let mut next = state.clone();
                if f(&mut next, arg.clone()).enabled() {
                    out.push((format!("{name}({arg:?})"), next));
                }
            }
        }));
        self
    }

    /// States a property that must hold in every reachable state.
    pub fn theorem(mut self, name: &str, holds: impl Fn(&S) -> bool + 'static) -> Self {
        self.theorems.push(Theorem { name: name.to_owned(), holds: Box::new(holds), proof: Proof::Default });
        self
    }

    /// Proves the last stated theorem with `tactic`, like Lean's `by`.
    pub fn by(self, tactic: impl Tactic<S> + 'static) -> Self {
        self.prove_last(Proof::By(Box::new(tactic)))
    }

    /// Leaves the last stated theorem unchecked on purpose; it is listed in the report.
    pub fn sorry(self, reason: &str) -> Self {
        self.prove_last(Proof::Sorry(reason.to_owned()))
    }

    fn prove_last(mut self, proof: Proof<S>) -> Self {
        let theorem = self.theorems.last_mut().expect("`.by()` / `.sorry()` must follow `.theorem()`");
        theorem.proof = proof;
        self
    }

    /// Checks every theorem and returns `(name, verdict)` pairs without panicking.
    pub fn verify(&self) -> Vec<(&str, Verdict<S>)> {
        self.theorems
            .iter()
            .map(|theorem| {
                let verdict = match &theorem.proof {
                    Proof::Default => self.default_tactic.check(self, theorem),
                    Proof::By(tactic) => tactic.check(self, theorem),
                    Proof::Sorry(reason) => Verdict::Sorry { reason: reason.clone() },
                };
                (theorem.name.as_str(), verdict)
            })
            .collect()
    }

    /// Prints the report and panics if any theorem is refuted or inconclusive.
    pub fn run(self) {
        let mut failures = Vec::new();
        for (name, verdict) in self.verify() {
            match verdict {
                Verdict::Proved { states } => println!("  ✓ proved        {name}  (all {states} reachable states)"),
                Verdict::Bounded { states, depth } => {
                    println!("  ~ bounded       {name}  ({states} states, depth ≤ {depth})")
                }
                Verdict::Sampled { runs } => println!("  ~ sampled       {name}  ({runs} runs)"),
                Verdict::Sorry { reason } => println!("  ? sorry         {name} — {reason}"),
                Verdict::Inconclusive { states } => failures.push(format!(
                    "theorem `{name}` inconclusive after {states} states: raise the budget or accept a bound with `.depth(n)`"
                )),
                Verdict::Refuted { trace } => {
                    let steps: Vec<_> = trace
                        .iter()
                        .enumerate()
                        .map(|(i, (label, state))| format!("  {i:>3}  {label}  →  {state:?}"))
                        .collect();
                    failures.push(format!("theorem `{name}` refuted:\n{}", steps.join("\n")));
                }
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}
