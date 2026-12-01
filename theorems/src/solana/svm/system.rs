//! Solana runtime rules as theorems: instructions run on a real SVM, `decide` tries every order.

use gentzen::{Spec, check};
use gentzen_solana::{Account, Accounts, Svm, address};
use solana_system_interface::{instruction as system, program::ID as SYSTEM};

fn wallet(lamports: u64) -> Account {
    Account::new(lamports, 0, &SYSTEM)
}

fn total(s: &Accounts) -> u64 {
    s.0.iter().map(|(_, account)| account.lamports).sum()
}

/// Transfers and account creation move lamports between accounts but never mint or burn them.
#[gentzen::theorem(by = decide)]
fn lamports_are_conserved() -> Spec<Accounts> {
    let (alice, bob, vault, program) = (
        address("alice"),
        address("bob"),
        address("vault"),
        address("program"),
    );
    let svm = Svm::default();
    check(Accounts(vec![
        (alice, wallet(10)),
        (bob, wallet(0)),
        (vault, wallet(0)),
    ]))
    .trusting(svm.trusted())
    .action(
        "alice pays bob",
        [1, 5],
        svm.instruction(move |amt| system::transfer(&alice, &bob, amt)),
    )
    .action(
        "bob pays alice",
        [3],
        svm.instruction(move |amt| system::transfer(&bob, &alice, amt)),
    )
    .action(
        "alice creates vault",
        [2],
        svm.instruction(move |amt| system::create_account(&alice, &vault, amt, 8, &program)),
    )
    .theorem("lamports conserved", move |s| total(s) == 10)
}

/// Only the owner's signature moves lamports out: bob's unsigned debits of alice always fail.
#[gentzen::theorem(by = decide)]
fn no_theft_without_signature() -> Spec<Accounts> {
    let (alice, bob, carol) = (address("alice"), address("bob"), address("carol"));
    let svm = Svm::default();
    let unsigned_debit = move |amt| {
        let mut ix = system::transfer(&alice, &bob, amt);
        ix.accounts[0].is_signer = false;
        ix
    };
    check(Accounts(vec![
        (alice, wallet(10)),
        (bob, wallet(0)),
        (carol, wallet(0)),
    ]))
    .trusting(svm.trusted())
    .action(
        "alice pays carol",
        [1, 5],
        svm.instruction(move |amt| system::transfer(&alice, &carol, amt)),
    )
    .action(
        "bob takes from alice unsigned",
        [1, 5],
        svm.instruction(unsigned_debit),
    )
    .theorem("bob never gains", move |s| s.get(&bob).lamports == 0)
}

/// An address is created once: after that it stays owned by its program, with its size,
/// even if it is created again or receives more lamports.
#[gentzen::theorem(by = decide)]
fn accounts_are_created_once() -> Spec<Accounts> {
    let (alice, vault, program) = (address("alice"), address("vault"), address("program"));
    let svm = Svm::default();
    check(Accounts(vec![(alice, wallet(10)), (vault, wallet(0))]))
        .trusting(svm.trusted())
        .action(
            "create vault",
            [2, 3],
            svm.instruction(move |amt| system::create_account(&alice, &vault, amt, 8, &program)),
        )
        .action(
            "fund vault",
            [1],
            svm.instruction(move |amt| system::transfer(&alice, &vault, amt)),
        )
        .theorem("uncreated or the program's", move |s| {
            let vault = s.get(&vault);
            (vault.owner == SYSTEM && vault.data.is_empty())
                || (vault.owner == program && vault.data.len() == 8)
        })
        .theorem("lamports conserved", move |s| total(s) == 10)
}
