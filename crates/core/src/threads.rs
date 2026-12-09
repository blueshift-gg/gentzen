//! `threads`: theorems whose body spawns threads; its asserts must hold under every schedule a
//! tactic runs it with.

use crate::Verdict;

/// A tactic for a theorem that runs threads; it panics with the failing schedule on refutation.
#[diagnostic::on_unimplemented(
    message = "`{Self}` cannot check a theorem without arguments or a return value",
    note = "such a theorem runs threads: `by = interleave` or `by = schedule` from gentzen's `concurrency` feature; a spec theorem returns its `Spec`"
)]
pub trait ThreadTactic {
    fn name(&self) -> &'static str;
    /// What a verdict of this tactic relies on beyond the body, shown in the report.
    fn trusts(&self) -> &'static str;
    fn check(&self, body: fn()) -> Verdict<()>;
}

#[derive(Debug)]
#[must_use = "a theorem is not checked until `.by(tactic)`"]
pub struct Threads {
    // Kani builds no thread theorem; see the macro's `cfg(not(kani))` gate.
    #[cfg_attr(kani, allow(dead_code))]
    body: fn(),
}

/// States a theorem over every schedule of the threads `body` spawns.
pub fn threads(body: fn()) -> Threads {
    Threads { body }
}

impl Threads {
    #[cfg(not(kani))]
    pub fn by(self, tactic: impl ThreadTactic) {
        crate::forall::discharge::<(), Self>(tactic.name(), tactic.trusts(), || {
            tactic.check(self.body)
        });
    }
}
