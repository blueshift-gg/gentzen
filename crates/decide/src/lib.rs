//! `decide`: breadth-first search over every reachable state, like Lean's `decide`.

use std::collections::HashMap;

use gentzen_core::{Spec, State, Tactic, Theorem, Verdict};

#[derive(Debug, Clone)]
pub struct Decide {
    depth: Option<usize>,
    max_states: usize,
}

/// Searches until every reachable state is checked; gives up after 1M states.
pub fn decide() -> Decide {
    Decide {
        depth: None,
        max_states: 1_000_000,
    }
}

impl Decide {
    /// Accepts a bounded check: states more than `depth` actions from `init` are skipped.
    pub fn depth(mut self, depth: usize) -> Self {
        self.depth = Some(depth);
        self
    }

    pub fn max_states(mut self, max_states: usize) -> Self {
        self.max_states = max_states;
        self
    }
}

impl<S: State> Tactic<S> for Decide {
    fn name(&self) -> &'static str {
        "decide"
    }

    fn check(&self, spec: &Spec<S>, theorem: &Theorem<S>) -> Verdict<S> {
        // Each state maps to its BFS parent, so the first violation found has the shortest trace.
        let mut parents: HashMap<S, Option<(S, String)>> =
            HashMap::from([(spec.init().clone(), None)]);
        let mut frontier = vec![spec.init().clone()];
        let mut successors = Vec::new();
        let mut depth = 0;
        loop {
            let mut next = Vec::new();
            for state in &frontier {
                if !theorem.holds(state) {
                    return Verdict::Refuted {
                        trace: trace(&parents, state),
                    };
                }
                spec.successors(state, &mut successors);
                for (label, succ) in successors.drain(..) {
                    if !parents.contains_key(&succ) {
                        parents.insert(succ.clone(), Some((state.clone(), label)));
                        next.push(succ);
                    }
                }
            }
            let checked = parents.len() - next.len();
            if next.is_empty() {
                return Verdict::Proved { states: checked };
            }
            if self.depth == Some(depth) {
                return Verdict::Bounded {
                    states: checked,
                    depth,
                };
            }
            if parents.len() > self.max_states {
                return Verdict::Inconclusive { states: checked };
            }
            frontier = next;
            depth += 1;
        }
    }
}

fn trace<S: State>(parents: &HashMap<S, Option<(S, String)>>, last: &S) -> Vec<(String, S)> {
    let mut steps = Vec::new();
    let mut current = last.clone();
    while let Some((parent, label)) = &parents[&current] {
        steps.push((label.clone(), current));
        current = parent.clone();
    }
    steps.push(("init".to_owned(), current));
    steps.reverse();
    steps
}
