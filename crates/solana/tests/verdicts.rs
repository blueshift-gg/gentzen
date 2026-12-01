use gentzen_core::{Spec, Verdict};
use gentzen_decide::decide;
use gentzen_solana::{Account, Accounts, Pubkey, Svm};
use solana_system_interface::{instruction::transfer, program::ID as SYSTEM};

// Real system-program transfers: overdrafts fail in the runtime, so `decide` never enters them.
#[test]
fn system_transfers_on_the_svm() {
    let (alice, bob) = (Pubkey::new_unique(), Pubkey::new_unique());
    let svm = Svm::default();
    let spec = Spec::new(
        Accounts(vec![
            (alice, Account::new(10, 0, &SYSTEM)),
            (bob, Account::new(0, 0, &SYSTEM)),
        ]),
        decide(),
    )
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
        matches!(verdicts[0].1, Verdict::Proved { .. }),
        "{verdicts:?}"
    );
    let Verdict::Refuted { trace } = &verdicts[1].1 else {
        panic!("{verdicts:?}")
    };
    let labels: Vec<_> = trace.iter().map(|(label, _)| label.as_str()).collect();
    assert_eq!(labels, ["init", "alice pays(5)", "alice pays(5)"]);
}
