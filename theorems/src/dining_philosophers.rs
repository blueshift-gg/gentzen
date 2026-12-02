//! Dining philosophers: each alternates between thinking and eating, and needs both neighbouring
//! forks to eat. Taking the lower-numbered fork first breaks the circular wait, so no deadlock.

use gentzen::{Spec, spec};

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Philosopher {
    Thinking,
    HasFirstFork,
    Eating,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum ForkState {
    Free,
    Taken(usize), // index of philosopher who took the fork
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct Table<const N: usize> {
    philosophers: [Philosopher; N],
    forks: [ForkState; N],
}

impl<const N: usize> Table<N> {
    fn new() -> Self {
        Table {
            philosophers: [Philosopher::Thinking; N],
            forks: [ForkState::Free; N],
        }
    }

    /// Philosopher `i`'s forks, lower-numbered first; left-first instead deadlocks.
    fn forks_of(i: usize) -> (usize, usize) {
        let (left, right) = (i, (i + 1) % N);
        (left.min(right), left.max(right))
    }

    fn pick_up_fork(&mut self, fork: usize, phil: usize) -> Result<(), &'static str> {
        if self.forks[fork] != ForkState::Free {
            return Err("fork taken");
        }
        self.forks[fork] = ForkState::Taken(phil);
        Ok(())
    }

    fn step(&mut self, i: usize) -> Result<(), &'static str> {
        let (first, second) = Self::forks_of(i);
        self.philosophers[i] = match self.philosophers[i] {
            Philosopher::Thinking => {
                self.pick_up_fork(first, i)?;
                Philosopher::HasFirstFork
            }
            Philosopher::HasFirstFork => {
                self.pick_up_fork(second, i)?;
                Philosopher::Eating
            }
            Philosopher::Eating => {
                self.forks[first] = ForkState::Free;
                self.forks[second] = ForkState::Free;
                Philosopher::Thinking
            }
        };
        Ok(())
    }

    /// Whether philosopher `i` holds the forks its state says it holds, and no others.
    fn holds_own_forks(&self, i: usize) -> bool {
        let (first, second) = Self::forks_of(i);
        let held = |f: usize| self.forks[f] == ForkState::Taken(i);
        match self.philosophers[i] {
            Philosopher::Thinking => !held(first) && !held(second),
            Philosopher::HasFirstFork => held(first) && !held(second),
            Philosopher::Eating => held(first) && held(second),
        }
    }
}

/// However 7 philosophers interleave, neighbours never eat at once and the table never
/// deadlocks.
#[gentzen::theorem(by = decide)]
fn dining_philosophers() -> Spec<Table<7>> {
    const N: usize = 7;
    spec(Table::<N>::new())
        .action("step", 0..N, Table::step)
        .theorem("neighbours never both eat", |s| {
            (0..N).all(|i| {
                s.philosophers[i] != Philosopher::Eating
                    || s.philosophers[(i + 1) % N] != Philosopher::Eating
            })
        })
        .theorem("each holds exactly the forks its state says", |s| {
            (0..N).all(|i| s.holds_own_forks(i))
        })
        // `Spec` has no deadlock primitive: some philosopher must be able to move.
        .theorem("no deadlock", |s| (0..N).any(|i| s.clone().step(i).is_ok()))
        .reachable("philosopher 0 eats", |_, _, s| {
            s.philosophers[0] == Philosopher::Eating
        })
        .reachable("philosopher 1 eats", |_, _, s| {
            s.philosophers[1] == Philosopher::Eating
        })
        .reachable("philosopher 2 eats", |_, _, s| {
            s.philosophers[2] == Philosopher::Eating
        })
        // Liveness: a step enabled again and again is eventually taken. Weak fairness (`.fair`)
        // is not enough: a neighbour could take the fork back between philosopher 0's turns.
        .strong_fair("step")
        .eventually("someone eats", |s| {
            s.philosophers.contains(&Philosopher::Eating)
        })
        .leads_to(
            "an eating philosopher puts the forks down",
            |s| s.philosophers[0] == Philosopher::Eating,
            |s| s.philosophers[0] == Philosopher::Thinking,
        )
        .leads_to(
            "philosopher 0 never starves",
            |s| s.philosophers[0] == Philosopher::HasFirstFork,
            |s| s.philosophers[0] == Philosopher::Eating,
        )
}
