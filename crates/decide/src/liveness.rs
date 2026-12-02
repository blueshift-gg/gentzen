//! Liveness: search the whole state graph for a behavior that never reaches `to`, a dead end
//! or a fair cycle among the states where `to` fails. Like TLC, but behaviors never stutter
//! forever while an action is enabled (TLA+ would need fairness on `Next` for that).

use std::collections::{HashMap, VecDeque};

use gentzen_core::{Predicate, Spec, State, Step, Verdict};

/// Steps as `(label, state index)`, the form traces are built from.
type Path = Vec<(String, usize)>;
type Edge = (Step, String, usize);

struct Graph<S> {
    states: Vec<S>,
    /// Each state's enabled steps as `(step, label, target)`; fairness goes by `step`.
    edges: Vec<Vec<Edge>>,
    /// Each state's BFS parent `(state, edge)`, so paths from `init` are shortest.
    parent: Vec<Option<(usize, usize)>>,
}

pub(crate) fn check<S: State>(
    spec: &Spec<S>,
    from: Option<&Predicate<S>>,
    to: &Predicate<S>,
    max_states: usize,
) -> Verdict<S> {
    let Some(graph) = explore(spec, max_states) else {
        return Verdict::Inconclusive { states: max_states };
    };
    let waiting: Vec<bool> = graph.states.iter().map(|state| !to(state)).collect();
    let starts = match from {
        None => vec![0],
        Some(from) => (0..graph.states.len())
            .filter(|&i| from(&graph.states[i]))
            .collect(),
    };
    // States a behavior reaches from a start while still waiting for `to`, in BFS order.
    let mut region: HashMap<usize, Option<(usize, usize)>> = HashMap::new();
    let mut order: Vec<usize> = starts.into_iter().filter(|&i| waiting[i]).collect();
    region.extend(order.iter().map(|&i| (i, None)));
    let mut queue: VecDeque<usize> = order.iter().copied().collect();
    while let Some(i) = queue.pop_front() {
        for (edge, (_, _, j)) in graph.edges[i].iter().enumerate() {
            if waiting[*j] && !region.contains_key(j) {
                region.insert(*j, Some((i, edge)));
                order.push(*j);
                queue.push_back(*j);
            }
        }
    }
    let trace = |steps: Path| -> Vec<(String, S)> {
        let state = |i: usize| graph.states[i].clone();
        steps
            .into_iter()
            .map(|(label, i)| (label, state(i)))
            .collect()
    };
    if let Some(&end) = order.iter().find(|&&i| graph.edges[i].is_empty()) {
        let mut steps = path(&graph, &region, end);
        let last = steps.last_mut().expect("a path starts at init");
        last.0.push_str("  ⏹ stops: no action is enabled");
        return Verdict::Refuted {
            trace: trace(steps),
        };
    }
    let inside = |i: usize| region.contains_key(&i);
    for scc in components(&graph.edges, &order, inside) {
        if let Some((scc, cycle)) = fair_component(spec, &graph, scc) {
            let mut steps = path(&graph, &region, scc[0]);
            let back = steps.len() - 1;
            steps.extend(cycle);
            let last = steps.last_mut().expect("a cycle has a step");
            last.0.push_str(&format!("  ↺ back to step {back}"));
            return Verdict::Refuted {
                trace: trace(steps),
            };
        }
    }
    Verdict::Checked {
        states: graph.states.len(),
    }
}

/// Every reachable state and step, or `None` past `max_states`.
fn explore<S: State>(spec: &Spec<S>, max_states: usize) -> Option<Graph<S>> {
    let mut graph = Graph {
        states: vec![spec.init().clone()],
        edges: Vec::new(),
        parent: vec![None],
    };
    let mut index = HashMap::from([(spec.init().clone(), 0)]);
    let mut successors = Vec::new();
    let mut at = 0;
    while at < graph.states.len() {
        spec.successors(&graph.states[at], &mut successors);
        let mut edges = Vec::new();
        for (step, label, next) in successors.drain(..) {
            let target = match index.get(&next) {
                Some(&target) => target,
                None => {
                    let target = graph.states.len();
                    if target >= max_states {
                        return None;
                    }
                    index.insert(next.clone(), target);
                    graph.states.push(next);
                    graph.parent.push(Some((at, edges.len())));
                    target
                }
            };
            edges.push((step, label, target));
        }
        graph.edges.push(edges);
        at += 1;
    }
    Some(graph)
}

/// The steps from `init` to `target`: BFS parents to the region, then region parents.
fn path<S>(
    graph: &Graph<S>,
    region: &HashMap<usize, Option<(usize, usize)>>,
    target: usize,
) -> Path {
    let mut steps = Vec::new();
    let mut at = target;
    while let Some(Some((parent, edge))) = region.get(&at) {
        steps.push((graph.edges[*parent][*edge].1.clone(), at));
        at = *parent;
    }
    while let Some((parent, edge)) = graph.parent[at] {
        steps.push((graph.edges[parent][edge].1.clone(), at));
        at = parent;
    }
    steps.push(("init".to_owned(), at));
    steps.reverse();
    steps
}

/// Strongly connected components of the states `inside` admits, by iterative Tarjan.
fn components(
    edges: &[Vec<Edge>],
    roots: &[usize],
    inside: impl Fn(usize) -> bool,
) -> Vec<Vec<usize>> {
    const NONE: usize = usize::MAX;
    let (mut index, mut low) = (vec![NONE; edges.len()], vec![NONE; edges.len()]);
    let (mut on_stack, mut stack, mut found, mut next) =
        (vec![false; edges.len()], Vec::new(), Vec::new(), 0);
    for &root in roots {
        if index[root] != NONE {
            continue;
        }
        let mut work = vec![(root, 0)];
        (index[root], low[root], on_stack[root]) = (next, next, true);
        stack.push(root);
        next += 1;
        while let Some(&(v, at)) = work.last() {
            match edges[v].get(at) {
                Some((_, _, w)) => {
                    work.last_mut().expect("just read").1 += 1;
                    let w = *w;
                    if !inside(w) {
                        continue;
                    }
                    if index[w] == NONE {
                        (index[w], low[w], on_stack[w]) = (next, next, true);
                        stack.push(w);
                        next += 1;
                        work.push((w, 0));
                    } else if on_stack[w] {
                        low[v] = low[v].min(index[w]);
                    }
                }
                None => {
                    work.pop();
                    if let Some(&(u, _)) = work.last() {
                        low[u] = low[u].min(low[v]);
                    }
                    if low[v] == index[v] {
                        let mut component = Vec::new();
                        while let Some(w) = stack.pop() {
                            on_stack[w] = false;
                            component.push(w);
                            if w == v {
                                break;
                            }
                        }
                        found.push(component);
                    }
                }
            }
        }
    }
    found
}

/// A fair cycle in `scc` or in a part of it, with the component it runs through. A strongly
/// fair step enabled in a component but never taken inside starves every cycle through its
/// states, so those states go and the rest splits into components again (Emerson–Lei).
fn fair_component<S: State>(
    spec: &Spec<S>,
    graph: &Graph<S>,
    scc: Vec<usize>,
) -> Option<(Vec<usize>, Path)> {
    // A work list, not recursion: pruning can nest once per strong step.
    let mut work = vec![scc];
    while let Some(mut scc) = work.pop() {
        // States are numbered in BFS order, so the trace enters the cycle closest to `init`.
        scc.sort_unstable();
        let member = |i: usize| scc.binary_search(&i).is_ok();
        let edges = || scc.iter().flat_map(|&i| graph.edges[i].iter());
        // A lone state without a self-loop is no cycle; skipping it keeps acyclic regions linear.
        if !edges().any(|(_, _, j)| member(*j)) {
            continue;
        }
        let strong_steps = edges().map(|(step, _, _)| *step);
        let mut strong: Vec<Step> = strong_steps.filter(|&s| spec.is_strongly_fair(s)).collect();
        strong.sort_unstable();
        strong.dedup();
        let mut taken: Vec<Step> = edges()
            .filter(|(step, _, j)| member(*j) && strong.binary_search(step).is_ok())
            .map(|(step, _, _)| *step)
            .collect();
        taken.sort_unstable();
        taken.dedup();
        if taken.len() == strong.len() {
            if let Some(cycle) = fair_cycle(spec, graph, &scc, &strong) {
                return Some((scc, cycle));
            }
            continue;
        }
        let starving =
            |s: &Step| strong.binary_search(s).is_ok() && taken.binary_search(s).is_err();
        let enables_starving = |i: usize| graph.edges[i].iter().any(|(s, _, _)| starving(s));
        let rest: Vec<usize> = scc
            .iter()
            .copied()
            .filter(|&i| !enables_starving(i))
            .collect();
        if rest.is_empty() {
            continue;
        }
        let inside = |i: usize| rest.binary_search(&i).is_ok();
        work.extend(components(&graph.edges, &rest, inside));
    }
    None
}

/// A cycle through `scc` that is fair, starting and ending at `scc[0]`, or `None`.
/// Weak fairness holds iff each fair step enabled in every state is taken inside, and each
/// one enabled only somewhere passes a state where it is disabled. Each of the `strong` steps
/// has an edge inside, and the cycle takes them all.
fn fair_cycle<S: State>(
    spec: &Spec<S>,
    graph: &Graph<S>,
    scc: &[usize],
    strong: &[Step],
) -> Option<Path> {
    let member = |i: usize| scc.binary_search(&i).is_ok();
    let internal = |i: usize| {
        let edges = graph.edges[i].iter().enumerate();
        edges.filter(move |(_, (_, _, j))| member(*j))
    };
    let start = scc[0];
    // A lone state without a self-loop is no cycle.
    let first = internal(start).next()?.0;
    let mut fair: Vec<Step> = scc
        .iter()
        .flat_map(|&i| graph.edges[i].iter().map(|(step, _, _)| *step))
        .filter(|&step| spec.is_fair(step))
        .collect();
    fair.sort_unstable();
    fair.dedup();
    let enabled = |i: usize, step: Step| graph.edges[i].iter().any(|(s, _, _)| *s == step);
    let taking = |step: Step| {
        scc.iter().find_map(|&i| {
            let mut edges = internal(i);
            let edge = edges.find(|(_, (s, _, _))| *s == step);
            edge.map(|(edge, _)| (i, Some(edge)))
        })
    };
    // Waypoints: an edge to take, or a state to visit.
    let mut waypoints = vec![(start, Some(first))];
    for &step in strong {
        waypoints.push(taking(step).expect("a strong step left in a component is taken inside"));
    }
    // A strong step taken above is also weakly fair.
    for step in fair
        .into_iter()
        .filter(|step| strong.binary_search(step).is_err())
    {
        match scc.iter().find(|&&i| !enabled(i, step)) {
            Some(&disabled) => waypoints.push((disabled, None)),
            None => waypoints.push(taking(step)?),
        }
    }
    let mut cycle = Vec::new();
    let mut at = start;
    for (state, edge) in waypoints {
        cycle.extend(walk(graph, &member, at, state));
        at = state;
        if let Some(edge) = edge {
            let (_, label, target) = &graph.edges[state][edge];
            cycle.push((label.clone(), *target));
            at = *target;
        }
    }
    cycle.extend(walk(graph, &member, at, start));
    Some(cycle)
}

/// The shortest steps from `from` to `to` through `member` states; empty if they are equal.
fn walk<S>(graph: &Graph<S>, member: &impl Fn(usize) -> bool, from: usize, to: usize) -> Path {
    let mut parent: HashMap<usize, (usize, usize)> = HashMap::new();
    let mut queue = VecDeque::from([from]);
    while let Some(i) = queue.pop_front() {
        if i == to {
            break;
        }
        for (edge, (_, _, j)) in graph.edges[i].iter().enumerate() {
            if member(*j) && *j != from && !parent.contains_key(j) {
                parent.insert(*j, (i, edge));
                queue.push_back(*j);
            }
        }
    }
    let mut steps = Vec::new();
    let mut at = to;
    while at != from {
        let (i, edge) = parent[&at];
        steps.push((graph.edges[i][edge].1.clone(), at));
        at = i;
    }
    steps.reverse();
    steps
}
