use gentzen_core::{Spec, Verdict};
use gentzen_decide::decide;
use gentzen_solana::{Account, Accounts, Pubkey, Svm};
use solana_system_interface::{instruction::transfer, program::ID as SYSTEM};

// Real system-program transfers: overdrafts fail in the runtime, so `decide` never enters them.
#[test]
fn system_transfers_on_the_svm() {
    let (alice, bob) = (Pubkey::new_unique(), Pubkey::new_unique());
    let svm = Svm::default();
    let spec = Spec::new(Accounts(vec![
        (alice, Account::new(10, 0, &SYSTEM)),
        (bob, Account::new(0, 0, &SYSTEM)),
    ]))
    .by(decide())
    .action(
        "alice pays",
        [5, 7],
        svm.instruction(move |amt| transfer(&alice, &bob, amt)),
    )
    .action(
        "bob pays",
        [3],
        svm.instruction(move |amt| transfer(&bob, &alice, amt)),
    )
    .theorem("lamports conserved", move |s| {
        s.get(&alice).lamports + s.get(&bob).lamports == 10
    })
    .theorem("alice never empties", move |s| s.get(&alice).lamports > 0);

    let verdicts = spec.verify();
    assert!(
        matches!(verdicts[0].1, Verdict::Checked { .. }),
        "{verdicts:?}"
    );
    let Verdict::Refuted { trace } = &verdicts[1].1 else {
        panic!("{verdicts:?}")
    };
    let labels: Vec<_> = trace.iter().map(|(label, _)| label.as_str()).collect();
    assert_eq!(labels, ["init", "alice pays(5)", "alice pays(5)"]);
}

// A relay works only if its second instruction sees the first one's lamports; a broken relay
// (bob can never pay 20×) moves nothing; with `rent()`, bob can never hold dust.
#[test]
fn transactions_are_atomic_and_rent_is_enforced() {
    let (alice, bob, carol) = (
        Pubkey::new_unique(),
        Pubkey::new_unique(),
        Pubkey::new_unique(),
    );
    // `Rent::default().minimum_balance(0)`: a wallet below it would be rent-paying.
    let exempt = 890_880;
    let svm = Svm::default().rent();
    let relay = |times| {
        move |amt| {
            vec![
                transfer(&alice, &bob, amt),
                transfer(&bob, &carol, times * amt),
            ]
        }
    };
    let spec = Spec::new(Accounts(vec![
        (alice, Account::new(10 * exempt, 0, &SYSTEM)),
        (bob, Account::new(0, 0, &SYSTEM)),
        (carol, Account::new(0, 0, &SYSTEM)),
    ]))
    .by(decide())
    .action("relay", [exempt], svm.transaction(alice, relay(1)))
    .action("broken relay", [exempt], svm.transaction(alice, relay(20)))
    .action(
        "alice sends bob dust",
        [1],
        svm.instruction(move |amt| transfer(&alice, &bob, amt)),
    )
    .theorem("bob never keeps lamports", move |s| {
        s.get(&bob).lamports == 0
    })
    .reachable("carol relayed to", move |_, _, s| {
        s.get(&carol).lamports > 0
    });
    let verdicts = spec.verify();
    assert!(
        matches!(verdicts[0].1, Verdict::Checked { .. }),
        "{verdicts:?}"
    );
    assert!(
        matches!(verdicts[1].1, Verdict::Reached { .. }),
        "{verdicts:?}"
    );
    // A failed transaction leaves every account as it was.
    let broken = svm.transaction(alice, relay(20));
    let mut accounts = spec.init().clone();
    assert!(broken(&mut accounts, exempt).is_err());
    assert_eq!(accounts, *spec.init());
}
