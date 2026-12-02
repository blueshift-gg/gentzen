//! Specs, theorems, tactics and verdicts shared by every gentzen tactic.

mod forall;
mod report;

use std::fmt::{self, Debug};
use std::hash::Hash;
use std::rc::Rc;

pub use forall::{Arbitrary, Claim, FnTactic, Forall, Outcome, Rejected, assume, forall};
pub use report::run_theorem;

/// What `#[derive(gentzen::Arbitrary)]` expands to, so consumers depend on gentzen alone.
#[doc(hidden)]
pub mod __private {
    pub use bolero_generator::{Driver, TypeGenerator};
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

type StepFn<S> = Box<dyn Fn(&S, &str, &S) -> bool>;
/// A property of one state.
pub type Predicate<S> = dyn Fn(&S) -> bool;
type StateFn<S> = Box<Predicate<S>>;

enum Property<S> {
    /// Holds in every reachable state.
    State(StateFn<S>),
    /// Holds for every step `(before, label, after)`.
    Step(StepFn<S>),
    /// Holds for at least one reachable step.
    Reachable(StepFn<S>),
    /// `init` satisfies the first, and every step `(before, label, after)` the second.
    Refines(StateFn<S>, StepFn<S>),
    /// Every behavior from a `from` state (`None`: from `init`) reaches a `to` state.
    LeadsTo {
        from: Option<StateFn<S>>,
        to: StateFn<S>,
    },
}

pub struct Theorem<S> {
    name: String,
    property: Property<S>,
    /// Why it is left unchecked, if it is.
    sorry: Option<String>,
}

/// What one step means for a theorem.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Judged {
    Holds,
    Breaks,
    /// The step witnesses a `reachable` theorem.
    Reaches,
}

impl<S> Theorem<S> {
    /// What reaching `state` by `step` (`None` for `init`) means for this theorem.
    pub fn judge(&self, step: Option<(&S, &str)>, state: &S) -> Judged {
        let held = |held: bool| if held { Judged::Holds } else { Judged::Breaks };
        match &self.property {
            Property::State(holds) => held(holds(state)),
            Property::Step(holds) => {
                held(step.is_none_or(|(before, label)| holds(before, label, state)))
            }
            Property::Reachable(wanted)
                if step.is_some_and(|(before, label)| wanted(before, label, state)) =>
            {
                Judged::Reaches
            }
            Property::Refines(init, refines) => held(match step {
                None => init(state),
                Some((before, label)) => refines(before, label, state),
            }),
            Property::Reachable(_) | Property::LeadsTo { .. } => Judged::Holds,
        }
    }

    /// A liveness theorem's `(from, to)`; `from` is `None` for `eventually`. Steps cannot
    /// judge these: they need whole behaviors, so `judge` always says `Holds`.
    pub fn liveness(&self) -> Option<(Option<&Predicate<S>>, &Predicate<S>)> {
        match &self.property {
            Property::LeadsTo { from, to } => Some((from.as_deref(), to.as_ref())),
            _ => None,
        }
    }

    /// `true` for `reachable` theorems, which a search proves by finding one witness.
    pub fn is_reachability(&self) -> bool {
        matches!(self.property, Property::Reachable(_))
    }
}

impl<S> Debug for Theorem<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Theorem")
            .field("name", &self.name)
            .finish_non_exhaustive()
    }
}

/// Runs `f(arg)` on a clone of a state: the labelled next state, or `None` if not enabled.
fn labelled<S, A, R, F>(
    name: &str,
    f: F,
) -> impl Fn(&S, &A) -> Option<(String, S)> + use<S, A, R, F>
where
    S: Clone,
    A: Clone + Debug,
    R: Enabled,
    F: Fn(&mut S, A) -> R,
{
    let name = name.to_owned();
    move |state, arg| {
        let mut next = state.clone();
        f(&mut next, arg.clone())
            .enabled()
            .then(|| (format!("{name}({arg:?})"), next))
    }
}

/// Pushes every enabled `(label, next_state)` of one action.
type AllSteps<S> = Box<dyn Fn(&S, &mut Vec<(usize, String, S)>)>;

/// Which action and listed argument a step is: its identity, unlike its printed label.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Step {
    pub action: usize,
    pub arg: usize,
}
/// One step with a random argument, `None` if it is not enabled.
type AnyStep<S> = Box<dyn Fn(&S) -> Option<(String, S)>>;

struct Action<S> {
    name: String,
    /// `None` when the argument is any value (`action_any`), which no search can list.
    all: Option<AllSteps<S>>,
    any: AnyStep<S>,
}

pub struct Spec<S> {
    init: S,
    actions: Vec<Action<S>>,
    theorems: Vec<Theorem<S>>,
    /// Set once, by `.by(..)`.
    tactic: Option<Box<dyn Tactic<S>>>,
    /// What the actions rely on, e.g. an SVM and its programs; added by `.trusting(..)`.
    trusting: Vec<String>,
    /// Indexes of the actions under weak fairness, added by `.fair(..)`.
    fair: Vec<usize>,
    /// Indexes of the actions under strong fairness, added by `.strong_fair(..)`.
    strong: Vec<usize>,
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
    pub fn new(init: S) -> Self {
        Self {
            init,
            actions: Vec::new(),
            theorems: Vec::new(),
            tactic: None,
            trusting: Vec::new(),
            fair: Vec::new(),
            strong: Vec::new(),
        }
    }

    pub fn init(&self) -> &S {
        &self.init
    }

    /// Pushes every enabled `(step, label, next_state)` reachable from `state` in one action.
    /// Panics on an `action_any`, whose arguments cannot be listed; check `unlisted()` first.
    pub fn successors(&self, state: &S, out: &mut Vec<(Step, String, S)>) {
        let mut listed = Vec::new();
        for (action, steps) in self.actions.iter().enumerate() {
            let all = steps
                .all
                .as_ref()
                .expect("an `action_any` has no list of steps");
            all(state, &mut listed);
            let step = |arg| Step { action, arg };
            out.extend(
                listed
                    .drain(..)
                    .map(|(arg, label, next)| (step(arg), label, next)),
            );
        }
    }

    /// Whether `step` belongs to a `.fair(..)` action.
    pub fn is_fair(&self, step: Step) -> bool {
        self.fair.contains(&step.action)
    }

    /// Whether `step` belongs to a `.strong_fair(..)` action.
    pub fn is_strongly_fair(&self, step: Step) -> bool {
        self.strong.contains(&step.action)
    }

    /// The first `action_any`, which an exhaustive search cannot enumerate.
    pub fn unlisted(&self) -> Option<&str> {
        let unlisted = self.actions.iter().find(|action| action.all.is_none());
        unlisted.map(|action| action.name.as_str())
    }

    /// One step by a random action and argument, drawn with `bolero_generator::any::any`; `None`
    /// if that step is not enabled.
    pub fn random_step(&self, state: &S) -> Option<(String, S)> {
        let at = bolero_generator::any::any::<usize>() % self.actions.len().max(1);
        (self.actions.get(at)?.any)(state)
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
        R: Enabled + 'static,
    {
        let step = Rc::new(labelled(name, f));
        let domain: Rc<[A]> = domain.into_iter().collect();
        let (every, listed) = (Rc::clone(&step), Rc::clone(&domain));
        self.actions.push(Action {
            name: name.to_owned(),
            all: Some(Box::new(move |state, out| {
                let steps = listed.iter().enumerate();
                out.extend(steps.filter_map(|(at, arg)| {
                    every(state, arg).map(|(label, next)| (at, label, next))
                }));
            })),
            any: Box::new(move |state| {
                let arg =
                    domain.get(bolero_generator::any::any::<usize>() % domain.len().max(1))?;
                step(state, arg)
            }),
        });
        self
    }

    /// Adds an action tried with any value of `A`, so only random walks (`by = plausible`)
    /// check it; `decide` needs the listed arguments of `action`.
    pub fn action_any<A, R>(mut self, name: &str, f: impl Fn(&mut S, A) -> R + 'static) -> Self
    where
        A: Arbitrary,
        R: Enabled + 'static,
    {
        let step = labelled(name, f);
        self.actions.push(Action {
            name: name.to_owned(),
            all: None,
            any: Box::new(move |state| step(state, &bolero_generator::any::any::<A>())),
        });
        self
    }

    fn push_theorem(mut self, name: &str, property: Property<S>) -> Self {
        self.theorems.push(Theorem {
            name: name.to_owned(),
            property,
            sorry: None,
        });
        self
    }

    /// States a property that must hold in every reachable state.
    pub fn theorem(self, name: &str, holds: impl Fn(&S) -> bool + 'static) -> Self {
        self.push_theorem(name, Property::State(Box::new(holds)))
    }

    /// States a property of every step `(before, label, after)`, e.g. who may move funds.
    pub fn step_theorem(self, name: &str, holds: impl Fn(&S, &str, &S) -> bool + 'static) -> Self {
        self.push_theorem(name, Property::Step(Box::new(holds)))
    }

    /// States that some reachable step `(before, label, after)` satisfies `wanted`, e.g. that
    /// the owner can withdraw at all; it guards the other theorems against holding vacuously.
    pub fn reachable(self, name: &str, wanted: impl Fn(&S, &str, &S) -> bool + 'static) -> Self {
        self.push_theorem(name, Property::Reachable(Box::new(wanted)))
    }

    /// States that this spec refines `model` under `abstraction`: the start maps to the model's
    /// start, and every step maps to a model step or to no change (stuttering). A state
    /// invariant proved of the model, e.g. by induction, then holds of every state checked here;
    /// liveness, `reachable` and step theorems do not carry over.
    pub fn refines<M: State>(
        self,
        name: &str,
        model: Spec<M>,
        abstraction: impl Fn(&S) -> M + 'static,
    ) -> Self {
        if let Some(action) = model.unlisted() {
            panic!("`.refines` lists the model's steps, but `{action}` takes any value");
        }
        let model = Rc::new(model);
        let abstraction = Rc::new(abstraction);
        let (start, to_model) = (Rc::clone(&model), Rc::clone(&abstraction));
        let init = move |state: &S| to_model(state) == *start.init();
        let step = move |before: &S, _: &str, after: &S| {
            let (from, to) = (abstraction(before), abstraction(after));
            from == to || {
                let mut steps = Vec::new();
                model.successors(&from, &mut steps);
                steps.iter().any(|(_, _, next)| *next == to)
            }
        };
        self.push_theorem(name, Property::Refines(Box::new(init), Box::new(step)))
    }

    /// States that every behavior eventually reaches a `to` state (TLA+ `<>to`). Behaviors never
    /// stop while an action is enabled; add `.fair(..)` for more. Only `decide` checks it.
    pub fn eventually(self, name: &str, to: impl Fn(&S) -> bool + 'static) -> Self {
        let property = Property::LeadsTo {
            from: None,
            to: Box::new(to),
        };
        self.push_theorem(name, property)
    }

    /// States that from every reachable `from` state, every behavior reaches a `to` state
    /// (TLA+ `from ~> to`), e.g. a request is always served. Only `decide` checks it.
    pub fn leads_to(
        self,
        name: &str,
        from: impl Fn(&S) -> bool + 'static,
        to: impl Fn(&S) -> bool + 'static,
    ) -> Self {
        let property = Property::LeadsTo {
            from: Some(Box::new(from)),
            to: Box::new(to),
        };
        self.push_theorem(name, property)
    }

    /// Weak fairness for each argument of `action`, like TLA+'s `\A i: WF(action(i))`: a step
    /// that stays enabled is eventually taken. Liveness theorems assume it.
    pub fn fair(mut self, action: &str) -> Self {
        let fair = self.named("fair", action);
        self.fair.extend(fair);
        self
    }

    /// Strong fairness for each argument of `action`, like TLA+'s `\A i: SF(action(i))`: a step
    /// enabled again and again, even if not continuously, is eventually taken. It can rule out
    /// starvation where weak fairness cannot.
    pub fn strong_fair(mut self, action: &str) -> Self {
        let strong = self.named("strong_fair", action);
        self.strong.extend(strong);
        self
    }

    /// The indexes of the actions called `action`; panics if there are none.
    fn named(&self, method: &str, action: &str) -> Vec<usize> {
        let named = self.actions.iter().enumerate();
        let found: Vec<usize> = named
            .filter(|(_, listed)| listed.name == action)
            .map(|(at, _)| at)
            .collect();
        assert!(
            !found.is_empty(),
            "`.{method}(\"{action}\")` names no action; add the action first"
        );
        found
    }

    /// Checks every theorem with `tactic`, like Lean's `by`; `#[gentzen::theorem(by = ..)]` calls it.
    pub fn by(mut self, tactic: impl Tactic<S> + 'static) -> Self {
        assert!(
            self.tactic.is_none(),
            "the tactic is given twice; with `#[gentzen::theorem(by = ..)]`, drop `.by(..)` from the body"
        );
        self.tactic = Some(Box::new(tactic));
        self
    }

    /// Names what the actions rely on, e.g. `svm.trusted()`, listed with each passing verdict
    /// like Lean's `#print axioms`; unenforced, so a forgotten one under-reports.
    pub fn trusting(mut self, what: impl Into<String>) -> Self {
        self.trusting.push(what.into());
        self
    }

    /// The tactic's trust base and everything given to `.trusting(..)`.
    fn trust_base(&self) -> String {
        let tactic = self.tactic.as_ref().map(|tactic| tactic.trusts());
        let all: Vec<&str> = tactic
            .into_iter()
            .chain(self.trusting.iter().map(String::as_str))
            .collect();
        all.join(", ")
    }

    /// Leaves the last stated theorem unchecked on purpose; it is listed in the report.
    pub fn sorry(mut self, reason: &str) -> Self {
        let theorem = self
            .theorems
            .last_mut()
            .expect("`.sorry()` must follow `.theorem()`");
        theorem.sorry = Some(reason.to_owned());
        self
    }

    /// Checks every theorem and returns `(name, verdict)` pairs without panicking.
    pub fn verify(&self) -> Vec<(&str, Verdict<S>)> {
        self.theorems
            .iter()
            .map(|theorem| (theorem.name.as_str(), self.check(theorem).1))
            .collect()
    }

    fn check(&self, theorem: &Theorem<S>) -> (&'static str, Verdict<S>) {
        match &theorem.sorry {
            None => {
                let tactic = self.tactic.as_ref().expect("no tactic: add `.by(..)`");
                (tactic.name(), tactic.check(self, theorem))
            }
            Some(reason) => (
                "",
                Verdict::Sorry {
                    reason: reason.clone(),
                },
            ),
        }
    }

    /// Prints the report and panics if any theorem is refuted or inconclusive.
    pub fn run(self) {
        let test = report::test_name();
        let trusts = self.trust_base();
        let failures: Vec<_> = self
            .theorems
            .iter()
            .filter_map(|theorem| {
                let name = test.as_ref().map_or_else(
                    || theorem.name.clone(),
                    |test| format!("{test}: {}", theorem.name),
                );
                // A tactic that panics (e.g. `decide` on an `action_any`) is recorded under its name.
                let checked =
                    std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.check(theorem)));
                match checked {
                    Ok((tactic, verdict)) => verdict.report(&name, tactic, &trusts),
                    Err(payload) => {
                        let tactic = self.tactic.as_ref().map_or("", |tactic| tactic.name());
                        let message = report::panic_message(&*payload);
                        report::record("error", &name, tactic, message);
                        std::panic::resume_unwind(payload);
                    }
                }
            })
            .collect();
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    }
}
