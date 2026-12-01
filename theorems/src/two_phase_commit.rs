//! Two-phase commit: a coordinator and resource managers agree to commit or abort.

use gentzen::{Spec, check};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Rm {
    Working,
    Prepared,
    Committed,
    Aborted,
}

/// Two-phase commit: a coordinator's decision (`None` until made) and 3 resource managers.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct TwoPhase {
    decision: Option<bool>,
    rms: [Rm; 3],
}

impl TwoPhase {
    fn rm(&mut self, i: usize, from: Rm, to: Rm) -> Result<(), &'static str> {
        if self.rms[i] != from {
            return Err("not in that state");
        }
        self.rms[i] = to;
        Ok(())
    }

    fn decide(&mut self, commit: bool) -> Result<(), &'static str> {
        let all_prepared = self.rms.iter().all(|&rm| rm == Rm::Prepared);
        if self.decision.is_some() || (commit && !all_prepared) {
            return Err("cannot decide");
        }
        self.decision = Some(commit);
        Ok(())
    }

    fn learn(&mut self, i: usize) -> Result<(), &'static str> {
        match self.decision {
            Some(true) => self.rm(i, Rm::Prepared, Rm::Committed),
            Some(false) if self.rms[i] != Rm::Aborted => {
                self.rms[i] = Rm::Aborted;
                Ok(())
            }
            _ => Err("nothing to learn"),
        }
    }
}

/// Two-phase commit is atomic: no resource manager commits while another aborts.
///
/// A manager may abort on its own only before it prepares; the coordinator commits only once
/// all have prepared, and may abort at any time before deciding.
#[gentzen::theorem(by = decide)]
fn two_phase_commit_is_atomic() -> Spec<TwoPhase> {
    let start = TwoPhase {
        decision: None,
        rms: [Rm::Working; 3],
    };
    check(start)
        .action("prepare", [0, 1, 2], |s, i| {
            s.rm(i, Rm::Working, Rm::Prepared)
        })
        .action("abort alone", [0, 1, 2], |s, i| {
            s.rm(i, Rm::Working, Rm::Aborted)
        })
        .action("decide", [true, false], TwoPhase::decide)
        .action("learn", [0, 1, 2], TwoPhase::learn)
        .theorem("atomic", |s| {
            !(s.rms.contains(&Rm::Committed) && s.rms.contains(&Rm::Aborted))
        })
        .theorem("commits only what the coordinator decided", |s| {
            !s.rms.contains(&Rm::Committed) || s.decision == Some(true)
        })
        .reachable("all commit", |_, _, s| s.rms == [Rm::Committed; 3])
}
