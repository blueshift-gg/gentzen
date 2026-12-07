//! Theorems about a spec: the properties a tactic checks and how one step affects each.

use std::fmt::{self, Debug};

use crate::Enabled;

type StepFn<S> = Box<dyn Fn(&S, &str, &S) -> bool>;

/// A property of one state.
pub type Predicate<S> = dyn Fn(&S) -> bool;

type StateFn<S> = Box<Predicate<S>>;

pub(crate) enum Property<S> {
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
    pub(crate) name: String,
    pub(crate) property: Property<S>,
    /// Why it is left unchecked, if it is.
    pub(crate) sorry: Option<String>,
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
pub(crate) fn labelled<S, A, R, F>(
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
