//! Peterson's two-process mutual exclusion lock.

use gentzen::{Spec, check};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Pc {
    Idle,
    SetTurn,
    Wait,
    Critical,
}

/// Peterson's lock for two processes, one atomic step per line of the algorithm.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Peterson {
    pc: [Pc; 2],
    flag: [bool; 2],
    turn: usize,
}

impl Peterson {
    fn step(&mut self, i: usize) -> Result<(), &'static str> {
        let j = 1 - i;
        self.pc[i] = match self.pc[i] {
            Pc::Idle => {
                self.flag[i] = true;
                Pc::SetTurn
            }
            Pc::SetTurn => {
                self.turn = j;
                Pc::Wait
            }
            Pc::Wait if self.flag[j] && self.turn == j => return Err("waiting"),
            Pc::Wait => Pc::Critical,
            Pc::Critical => {
                self.flag[i] = false;
                Pc::Idle
            }
        };
        Ok(())
    }
}

/// However the two processes interleave, Peterson's lock never lets both into the critical section.
#[gentzen::theorem(by = decide)]
fn peterson_mutual_exclusion() -> Spec<Peterson> {
    let start = Peterson {
        pc: [Pc::Idle; 2],
        flag: [false; 2],
        turn: 0,
    };
    check(start)
        .action("step", [0, 1], Peterson::step)
        .theorem("mutual exclusion", |s| s.pc != [Pc::Critical; 2])
        .reachable("process 0 enters", |_, _, s| s.pc[0] == Pc::Critical)
        .reachable("process 1 enters", |_, _, s| s.pc[1] == Pc::Critical)
}
