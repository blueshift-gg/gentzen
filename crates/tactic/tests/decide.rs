use gentzen_core::{Spec, Verdict};
use gentzen_tactic::decide::decide;

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
struct Vault {
    balance: u8,
    deposited: u8,
}

impl Vault {
    fn deposit(&mut self, n: u8) -> Result<(), ()> {
        if self.deposited + n > 20 {
            return Err(());
        }
        self.balance += n;
        self.deposited += n;
        Ok(())
    }

    fn withdraw(&mut self, n: u8) -> Result<(), ()> {
        if n > self.balance {
            return Err(());
        }
        self.balance -= n;
        Ok(())
    }

    fn uncapped_deposit(&mut self, n: u8) {
        self.balance = self.balance.wrapping_add(n);
        self.deposited = self.deposited.wrapping_add(n);
    }
}

fn vault() -> Spec<Vault> {
    Spec::new(Vault::default())
        .action("deposit", [1, 5], Vault::deposit)
        .action("withdraw", [1, 5], Vault::withdraw)
        .theorem("no overdraft", |v| v.balance <= v.deposited)
}

#[test]
fn verdicts_are_honest() {
    let spec = vault()
        .by(decide())
        .theorem("balance under 7", |v| v.balance < 7)
        .theorem("fees never exceed cap", |_| true)
        .sorry("fees not modelled yet");

    let verdicts = spec.verify();
    assert!(
        matches!(verdicts[0], ("no overdraft", Verdict::Checked { .. })),
        "{verdicts:?}"
    );
    let Verdict::Refuted { trace } = &verdicts[1].1 else {
        panic!("{verdicts:?}")
    };
    let labels: Vec<_> = trace.iter().map(|(label, _)| label.as_str()).collect();
    assert_eq!(labels, ["init", "deposit(5)", "deposit(5)"]);
    assert!(
        matches!(verdicts[2].1, Verdict::Sorry { .. }),
        "{verdicts:?}"
    );
    let steps = vault()
        .by(decide())
        .step_theorem("moves at most 5", |b, _, a| {
            a.balance.abs_diff(b.balance) <= 5
        })
        .step_theorem("withdrawals never grow it", |b, label, a| {
            !label.starts_with("withdraw") || a.balance < b.balance
        })
        .reachable("a full vault", |_, _, a| a.balance == 20)
        .reachable("over the cap", |_, _, a| a.balance > 20);
    let verdicts = steps.verify();
    assert!(
        matches!(verdicts[1].1, Verdict::Checked { .. }),
        "{verdicts:?}"
    );
    assert!(
        matches!(verdicts[2].1, Verdict::Checked { .. }),
        "{verdicts:?}"
    );
    let Verdict::Reached { trace } = &verdicts[3].1 else {
        panic!("{verdicts:?}")
    };
    assert_eq!(trace.len(), 5, "4 deposits of 5: {trace:?}");
    assert!(
        matches!(verdicts[4].1, Verdict::Unreachable { .. }),
        "{verdicts:?}"
    );

    let shallow = vault().by(decide().depth(2));
    let bounded = shallow.verify();
    assert!(
        matches!(bounded[0].1, Verdict::Bounded { depth: 2, .. }),
        "{bounded:?}"
    );
}

#[test]
fn exhausted_budget_is_inconclusive() {
    let spec = Spec::new(Vault::default())
        .action("deposit", [1], Vault::uncapped_deposit)
        .theorem("anything", |_| true)
        .by(decide().max_states(10));
    let verdicts = spec.verify();
    assert!(
        matches!(verdicts[0].1, Verdict::Inconclusive { .. }),
        "{verdicts:?}"
    );
}

/// A request that `serve` answers, while `tick` can run forever beside it.
#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
struct Server {
    pending: bool,
    clock: u8,
}

fn server() -> Spec<Server> {
    let request = |s: &mut Server, (): ()| (!s.pending).then(|| s.pending = true).ok_or(());
    let serve = |s: &mut Server, (): ()| s.pending.then(|| s.pending = false).ok_or(());
    Spec::new(Server::default())
        .action("request", [()], request)
        .action("serve", [()], serve)
        .action("tick", [()], |s: &mut Server, (): ()| {
            s.clock = (s.clock + 1) % 3
        })
        .leads_to("every request is served", |s| s.pending, |s| !s.pending)
        .by(decide())
}

#[test]
fn liveness_needs_fairness_and_finds_cycles_and_dead_ends() {
    // Unfair: `tick` forever while a request waits; the trace ends in a cycle.
    let unfair = server();
    let Verdict::Refuted { trace } = &unfair.verify()[0].1 else {
        panic!("an unfair server never has to serve")
    };
    let labels: Vec<_> = trace.iter().map(|(label, _)| label.as_str()).collect();
    assert_eq!(
        labels,
        [
            "init",
            "request(())",
            "tick(())",
            "tick(())",
            "tick(())  ↺ back to step 1"
        ]
    );
    // `serve` stays enabled while a request waits, so weak fairness takes it.
    let fair = server().fair("serve");
    let fair = fair.verify();
    assert!(
        matches!(fair[0].1, Verdict::Checked { states: 6 }),
        "{fair:?}"
    );
    // `serve` only works at clock 0, so it is enabled again and again but never continuously:
    // weak fairness may skip it forever, strong fairness may not.
    let intermittent = |fairness: fn(Spec<Server>, &str) -> Spec<Server>| {
        let serve = |s: &mut Server, (): ()| {
            (s.pending && s.clock == 0)
                .then(|| s.pending = false)
                .ok_or(())
        };
        let spec = Spec::new(Server {
            pending: true,
            clock: 0,
        })
        .action("serve", [()], serve)
        .action("tick", [()], |s: &mut Server, (): ()| {
            s.clock = (s.clock + 1) % 3
        })
        .leads_to("every request is served", |s| s.pending, |s| !s.pending);
        fairness(spec, "serve").by(decide())
    };
    let weak = intermittent(Spec::fair);
    assert!(matches!(weak.verify()[0].1, Verdict::Refuted { .. }));
    let strong = intermittent(Spec::strong_fair);
    let strong = strong.verify();
    assert!(matches!(strong[0].1, Verdict::Checked { .. }), "{strong:?}");
    // Pruning keeps what survives: `escape` is only possible from A, so a run may visit A
    // finitely often, then `spin` at B forever. A = 0, B = 1, goal = 2.
    let pruned = Spec::new(0u8)
        .action("move", [()], |s: &mut u8, (): ()| {
            (*s < 2).then(|| *s = 1 - *s).ok_or(())
        })
        .action("escape", [()], |s: &mut u8, (): ()| {
            (*s == 0).then(|| *s = 2).ok_or(())
        })
        .action("spin", [()], |s: &mut u8, (): ()| {
            (*s == 1).then_some(()).ok_or(())
        })
        .strong_fair("escape")
        .strong_fair("spin")
        .eventually("reaches the goal", |s| *s == 2)
        .by(decide());
    let pruned = pruned.verify();
    let Verdict::Refuted { trace } = &pruned[0].1 else {
        panic!("{pruned:?}")
    };
    assert_eq!(
        trace.last().map(|(label, _)| label.as_str()),
        Some("spin(())  ↺ back to step 1")
    );
    // Fairness goes by action, not by printed label: `spin(extra)` is not `spin`.
    let spin = Spec::new(false)
        .action("spin", [()], |_: &mut bool, (): ()| {})
        .action("spin(extra)", [()], |done: &mut bool, (): ()| *done = true)
        .fair("spin")
        .eventually("done", |done| *done)
        .by(decide());
    let spin = spin.verify();
    assert!(matches!(spin[0].1, Verdict::Refuted { .. }), "{spin:?}");
    // Counting stops at 2, short of 5.
    let count = |n: &mut u8, (): ()| (*n < 2).then(|| *n += 1).ok_or(());
    let stuck = Spec::new(0u8)
        .action("count", [()], count)
        .eventually("reaches 5", |n| *n == 5)
        .by(decide());
    let stuck = stuck.verify();
    let Verdict::Refuted { trace } = &stuck[0].1 else {
        panic!("{stuck:?}")
    };
    assert_eq!(
        trace.last().map(|(label, _)| label.as_str()),
        Some("count(())  ⏹ stops: no action is enabled")
    );
}
