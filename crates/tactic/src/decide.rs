//! `decide`: breadth-first search over every reachable state, like Lean's `decide`.
//! Liveness theorems search the whole state graph instead; see `liveness`.

mod liveness;

use std::collections::HashMap;

use gentzen_core::{Judged, Spec, State, Tactic, Theorem, Verdict};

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

    fn trusts(&self) -> &'static str {
        "the decide search"
    }

    fn check(&self, spec: &Spec<S>, theorem: &Theorem<S>) -> Verdict<S> {
        if let Some(action) = spec.unlisted() {
            panic!(
                "decide tries every listed argument, but `{action}` takes any value; use `by = plausible`"
            );
        }
        if let Some((from, to)) = theorem.liveness() {
            assert!(
                self.depth.is_none(),
                "liveness needs every reachable state; drop `depth`"
            );
            return liveness::check(spec, from, to, self.max_states);
        }
        let init = spec.init();
        if theorem.judge(None, init) == Judged::Breaks {
            return Verdict::Refuted {
                trace: vec![("init".to_owned(), init.clone())],
            };
        }
        let reachability = theorem.is_reachability();
        // Reachability without a witness within the bound decides nothing.
        let bounded = |states, depth| match reachability {
            true => Verdict::Inconclusive { states },
            false => Verdict::Bounded { states, depth },
        };
        if self.depth == Some(0) {
            return bounded(1, 0);
        }
        // Each state maps to its BFS parent, so the first violation found has the shortest trace.
        let mut parents: HashMap<S, Option<(S, String)>> = HashMap::from([(init.clone(), None)]);
        let mut frontier = vec![init.clone()];
        let mut successors = Vec::new();
        let mut depth = 0;
        loop {
            let mut next = Vec::new();
            // Every step is checked, also into a state seen before: step theorems judge the move.
            for state in &frontier {
                spec.successors(state, &mut successors);
                for (_, label, succ) in successors.drain(..) {
                    let judged = theorem.judge(Some((state, label.as_str())), &succ);
                    if judged != Judged::Holds {
                        let mut trace = trace(&parents, state);
                        trace.push((label, succ));
                        return match judged {
                            Judged::Reaches => Verdict::Reached { trace },
                            _ => Verdict::Refuted { trace },
                        };
                    }
                    if !parents.contains_key(&succ) {
                        parents.insert(succ.clone(), Some((state.clone(), label)));
                        next.push(succ);
                    }
                }
            }
            // Every state within `depth` actions is now checked.
            depth += 1;
            let states = parents.len();
            if next.is_empty() {
                return match reachability {
                    true => Verdict::Unreachable { states },
                    false => Verdict::Checked { states },
                };
            }
            if self.depth == Some(depth) {
                return bounded(states, depth);
            }
            if states > self.max_states {
                return Verdict::Inconclusive { states };
            }
            frontier = next;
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
