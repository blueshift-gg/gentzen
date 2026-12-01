use gentzen_core::{Spec, Verdict};
use gentzen_decide::decide;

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
