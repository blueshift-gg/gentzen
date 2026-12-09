//! `plausible`: random inputs with shrinking, like Lean's `plausible`. Evidence, never proof.
//! For a spec, random walks from `init`; those are not shrunk: a refutation is the first found.

use std::{
    cell::RefCell,
    panic::{AssertUnwindSafe, catch_unwind, resume_unwind},
    sync::{
        Mutex, PoisonError,
        atomic::{AtomicUsize, Ordering},
    },
};

use bolero::TargetLocation;
use gentzen_core::{
    Arbitrary, Claim, FnTactic, Inputs, Judged, Rejected, Spec, State, Tactic, Theorem, Verdict,
};

/// What every plausible verdict relies on: random inputs are only as good as their generators.
const TRUSTS: &str = "bolero's generators";

#[derive(Debug, Clone)]
pub struct Plausible {
    runs: usize,
    steps: usize,
}

pub fn plausible() -> Plausible {
    Plausible {
        runs: 1_000,
        steps: 20,
    }
}

impl Plausible {
    pub fn runs(mut self, runs: usize) -> Self {
        self.runs = runs;
        self
    }

    /// Actions per random walk when checking a spec.
    pub fn steps(mut self, steps: usize) -> Self {
        self.steps = steps;
        self
    }
}

#[derive(Default)]
struct Tally {
    accepted: AtomicUsize,
    /// The last refuting input; bolero reruns the shrunk one last.
    refuted: Mutex<Option<String>>,
}

impl FnTactic for Plausible {
    fn name(&self) -> &'static str {
        "plausible"
    }

    fn trusts(&self) -> &'static str {
        TRUSTS
    }

    fn check<A: Arbitrary, C: Claim<A>, G: Inputs<A>>(&self, claim: &C, inputs: &G) -> Verdict<A> {
        check_claim(
            location(bolero::__item_path__!(), None),
            self.runs,
            claim,
            inputs,
        )
    }
}

/// Coverage-guided inputs: under `cargo gentzen`, libFuzzer (through cargo-bolero) for as long as
/// `--fuzz-time` allows; under `cargo test`, random inputs like `plausible`.
#[derive(Debug, Clone)]
pub struct Fuzz {
    runs: usize,
}

pub fn fuzz() -> Fuzz {
    Fuzz { runs: 1_000 }
}

impl Fuzz {
    /// Random runs under `cargo test`; a fuzzing run is bounded by time instead.
    pub fn runs(mut self, runs: usize) -> Self {
        self.runs = runs;
        self
    }
}

impl FnTactic for Fuzz {
    fn name(&self) -> &'static str {
        "fuzz"
    }

    fn trusts(&self) -> &'static str {
        TRUSTS
    }

    fn check<A: Arbitrary, C: Claim<A>, G: Inputs<A>>(&self, claim: &C, inputs: &G) -> Verdict<A> {
        // `cargo bolero test <name>` selects a target by its test's name; `check!()` would name it
        // after this fn. bolero drops the first segment and the probe from `item_path`.
        let test = std::thread::current().name().unwrap_or("main").to_owned();
        let item_path = format!("gentzen::{test}::__bolero_item_path__");
        let item_path = Box::leak(item_path.into_boxed_str());
        let location = location(item_path, Some(test.replace("::", "__")));
        // cargo-bolero is listing targets: this one is printed, and nothing is to run.
        if !location.should_run() {
            std::process::exit(0);
        }
        check_claim(location, self.runs, claim, inputs)
    }
}

/// A bolero target in this crate, named `item_path`; its directory holds no corpus gentzen uses.
fn location(item_path: &'static str, test_name: Option<String>) -> TargetLocation {
    TargetLocation {
        package_name: env!("CARGO_PKG_NAME"),
        manifest_dir: env!("CARGO_MANIFEST_DIR"),
        module_path: module_path!(),
        file: file!(),
        line: line!(),
        item_path,
        test_name,
    }
}

/// Samples `claim` at `location`; a fuzzing engine never returns: it exits, or aborts on failure.
fn check_claim<A: Arbitrary, C: Claim<A>, G: Inputs<A>>(
    location: TargetLocation,
    runs: usize,
    claim: &C,
    inputs: &G,
) -> Verdict<A> {
    let tally = Tally::default();
    if let Err(payload) = catch_unwind(AssertUnwindSafe(|| {
        sample(location, runs, &AssertUnwindSafe(claim), inputs, &tally)
    })) {
        // Only a failing claim is a refutation; anything else is a bolero failure.
        if let Some(input) = tally
            .refuted
            .into_inner()
            .unwrap_or_else(PoisonError::into_inner)
        {
            panic!("theorem refuted at {input}");
        }
        resume_unwind(payload);
    }
    let accepted = tally.accepted.into_inner();
    // A precondition that rejects everything would otherwise pass vacuously.
    assert!(
        accepted > 0,
        "no generated input was accepted ({runs} requested)"
    );
    Verdict::Sampled { runs: accepted }
}

fn sample<A: Arbitrary, C: Claim<A>, G: Inputs<A>>(
    location: TargetLocation,
    runs: usize,
    claim: &AssertUnwindSafe<&C>,
    inputs: &G,
    tally: &Tally,
) {
    bolero::test(location)
        .with_generator(inputs)
        .with_iterations(runs)
        .cloned()
        .for_each(|args: A| {
            // Formatted only on refutation, so passing runs pay a clone, not a `Debug`.
            let kept = args.clone();
            let refute = || {
                let mut refuted = tally.refuted.lock().unwrap_or_else(PoisonError::into_inner);
                *refuted = Some(format!("{kept:?}"));
            };
            match catch_unwind(AssertUnwindSafe(|| claim.holds(args))) {
                Ok(true) => {
                    tally.accepted.fetch_add(1, Ordering::Relaxed);
                }
                Ok(false) => {
                    refute();
                    panic!("claim returned false");
                }
                Err(payload) if payload.is::<Rejected>() => {}
                Err(payload) => {
                    refute();
                    resume_unwind(payload);
                }
            }
        });
}

/// What the random walks found so far; the first refuting walk ends the search.
struct Walks<S> {
    runs: usize,
    /// Steps that were enabled, across all walks; none means nothing was checked.
    moved: usize,
    refuted: Option<Vec<(String, S)>>,
    reached: Option<Vec<(String, S)>>,
    /// A panic other than a refutation, e.g. an untracked account, rethrown after bolero.
    crashed: Option<Box<dyn std::any::Any + Send>>,
}

impl<S: State> Tactic<S> for Plausible {
    fn name(&self) -> &'static str {
        "plausible"
    }

    fn trusts(&self) -> &'static str {
        TRUSTS
    }

    fn check(&self, spec: &Spec<S>, theorem: &Theorem<S>) -> Verdict<S> {
        // A finite walk never shows that something is never reached.
        assert!(
            theorem.liveness().is_none(),
            "liveness needs whole behaviors; check it with `by = decide`"
        );
        let walks = RefCell::new(Walks {
            runs: 0,
            moved: 0,
            refuted: None,
            reached: None,
            crashed: None,
        });
        let reachability = theorem.is_reachability();
        // Safe: nothing unwinds through bolero; a walk's own panic is caught and kept.
        let context = AssertUnwindSafe((spec, theorem, &walks, self.steps));
        run_walks(self.runs, move || {
            let context = &context;
            let (spec, theorem, walks, steps) = context.0;
            let mut walks = walks.borrow_mut();
            // bolero cannot stop early; once there is a verdict, the remaining runs do nothing.
            let decided = walks.refuted.is_some() || (reachability && walks.reached.is_some());
            if decided || walks.crashed.is_some() {
                return;
            }
            match catch_unwind(AssertUnwindSafe(|| walk(spec, theorem, steps))) {
                // bolero ran out of input for an argument: skip the walk, as it skips such inputs.
                Err(payload) if payload.is::<bolero::generator::bolero_generator::any::Error>() => {
                }
                Err(payload) => walks.crashed = Some(payload),
                Ok((trace, moved, judged)) => {
                    walks.runs += 1;
                    walks.moved += moved;
                    match judged {
                        Judged::Holds => {}
                        Judged::Breaks => walks.refuted = Some(trace),
                        Judged::Reaches => walks.reached = Some(trace),
                    }
                }
            }
        });
        let walks = walks.into_inner();
        if let Some(payload) = walks.crashed {
            resume_unwind(payload);
        }
        match (walks.refuted, walks.reached) {
            (Some(trace), _) => Verdict::Refuted { trace },
            (None, Some(trace)) if reachability => Verdict::Reached { trace },
            // Not finding a step is no proof that it is unreachable.
            (None, _) if reachability => Verdict::Inconclusive { states: walks.runs },
            _ => {
                // Like `assume` rejecting every input: nothing ran, so nothing was sampled.
                assert!(
                    walks.moved > 0,
                    "no random step was enabled in {} walks; check the actions",
                    walks.runs
                );
                Verdict::Sampled { runs: walks.runs }
            }
        }
    }
}

/// One random walk of up to `steps` actions from `init`, stopping where the theorem breaks or
/// a `reachable` step is found. Returns the walk, how many steps were enabled, and the verdict.
fn walk<S: State>(
    spec: &Spec<S>,
    theorem: &Theorem<S>,
    steps: usize,
) -> (Vec<(String, S)>, usize, Judged) {
    let mut trace = vec![("init".to_owned(), spec.init().clone())];
    let judged = theorem.judge(None, spec.init());
    if judged != Judged::Holds {
        return (trace, 0, judged);
    }
    let mut moved = 0;
    for _ in 0..steps {
        let state = &trace.last().expect("a walk starts at init").1;
        let Some((label, next)) = spec.random_step(state) else {
            continue;
        };
        let judged = theorem.judge(Some((state, label.as_str())), &next);
        trace.push((label, next));
        moved += 1;
        if judged != Judged::Holds {
            return (trace, moved, judged);
        }
    }
    (trace, moved, Judged::Holds)
}

// Separate fn because `bolero::check!()` may `return;` early.
fn run_walks(runs: usize, walk: impl FnMut() + std::panic::RefUnwindSafe) {
    bolero::check!().with_iterations(runs).run(walk);
}
