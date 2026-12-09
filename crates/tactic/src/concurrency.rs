//! Concurrency tactics for gentzen. A theorem with no arguments and no return value runs threads;
//! its asserts must hold however they interleave. The code under test must use this module's
//! `sync` and `thread` instead of std's, which the tactics schedule.
//!
//! ```ignore
//! use gentzen::concurrency::{interleave, sync::{Arc, Mutex}, thread};
//!
//! #[gentzen::theorem(by = interleave)]                // every interleaving: checked
//! fn no_lost_update() { .. thread::spawn(..) .. assert_eq!(..) }
//! ```

use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

use gentzen_core::{__private::panic_message, ThreadTactic, Verdict};
use shuttle::{
    Config, Runner,
    scheduler::{DfsScheduler, PctScheduler, Scheduler},
};
pub use shuttle::{sync, thread};

/// Every schedule runs one step at a time in some order: weak memory orderings are not explored.
const TRUSTS: &str = "shuttle's scheduler, under sequential consistency";

/// Every interleaving of the threads, depth first: a model check of the body.
#[derive(Debug, Clone)]
pub struct Interleave {
    executions: usize,
}

pub fn interleave() -> Interleave {
    Interleave {
        executions: 100_000,
    }
}

impl Interleave {
    /// Most interleavings to run; reaching it leaves the theorem inconclusive.
    pub fn executions(mut self, executions: usize) -> Self {
        self.executions = executions;
        self
    }
}

impl ThreadTactic for Interleave {
    fn name(&self) -> &'static str {
        "interleave"
    }

    fn trusts(&self) -> &'static str {
        TRUSTS
    }

    fn check(&self, body: fn()) -> Verdict<()> {
        let executions = run(DfsScheduler::new(Some(self.executions), false), body);
        // Stopping at the bound may have skipped interleavings.
        if executions < self.executions {
            Verdict::Interleaved { executions }
        } else {
            Verdict::Inconclusive { states: executions }
        }
    }
}

/// Random schedules that favour few preemptions (PCT), where most concurrency bugs are.
#[derive(Debug, Clone)]
pub struct Schedule {
    runs: usize,
    depth: usize,
}

pub fn schedule() -> Schedule {
    Schedule {
        runs: 1_000,
        depth: 3,
    }
}

impl Schedule {
    pub fn runs(mut self, runs: usize) -> Self {
        self.runs = runs;
        self
    }

    /// PCT's bug depth: up to `depth - 1` priority changes per run; a bug needing more is found
    /// only by chance. At least 1.
    pub fn depth(mut self, depth: usize) -> Self {
        self.depth = depth;
        self
    }
}

impl ThreadTactic for Schedule {
    fn name(&self) -> &'static str {
        "schedule"
    }

    fn trusts(&self) -> &'static str {
        TRUSTS
    }

    fn check(&self, body: fn()) -> Verdict<()> {
        let runs = run(PctScheduler::new(self.depth, self.runs), body);
        Verdict::Sampled { runs }
    }
}

/// shuttle's own limits: a run that hits one decided nothing, so it is an error, not a refutation.
const LIMITS: [&str; 3] = [
    "exceeded max_steps bound",
    "did not exercise any concurrency",
    "requested random data from DFS",
];

/// Runs `body` under `scheduler`; a failing body is a refutation, whose schedule shuttle prints.
fn run(scheduler: impl Scheduler + 'static, body: fn()) -> usize {
    let outcome = catch_unwind(AssertUnwindSafe(|| {
        Runner::new(scheduler, Config::new()).run(body)
    }));
    let payload = match outcome {
        Ok(executions) => return executions,
        Err(payload) => payload,
    };
    let message = panic_message(&*payload);
    if LIMITS.iter().any(|limit| message.contains(limit)) {
        resume_unwind(payload);
    }
    panic!("theorem refuted: {message}; the failing schedule is printed above, for `replay`");
}

/// Reruns `body` on one schedule from a refutation, to debug it.
pub fn replay(body: fn(), schedule: &str) {
    shuttle::replay(body, schedule);
}
