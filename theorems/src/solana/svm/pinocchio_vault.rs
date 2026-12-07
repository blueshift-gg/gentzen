//! The vault program (`theorems/solana-programs/pinocchio-vault`) on a real SVM, with rent
//! enforced. Run `scripts/build-programs.sh` after changing the program: these load
//! `tests/fixtures/*.so`.

use gentzen::{Spec, spec};
use gentzen_solana::{
    Account, AccountMeta, Accounts, Instruction, InstructionError, Pubkey, Svm, address,
    system_program, wallet,
};
use pinocchio_vault::{DEPOSIT, WITHDRAW};

use crate::lamports::{Lamports, Transfer, VAULT_RENT, WALLET, start, transfer};

/// Random walks draw any `u32` amount, so their wallets must afford many of them.
const SOL: u64 = 1_000_000_000;

fn call(program: Pubkey, tag: u8, amount: u32, accounts: Vec<AccountMeta>) -> Instruction {
    let mut data = vec![tag];
    data.extend(u64::from(amount).to_le_bytes());
    Instruction::new_with_bytes(program, &data, accounts)
}

/// Adds an action over the listed `amounts`, or over any `u32` amount when there is no list.
fn act(
    spec: Spec<Accounts>,
    amounts: Option<&[u32]>,
    name: &str,
    step: impl Fn(&mut Accounts, u32) -> Result<(), InstructionError> + 'static,
) -> Spec<Accounts> {
    match amounts {
        Some(listed) => spec.action(name, listed.to_vec(), step),
        None => spec.action_any(name, step),
    }
}

/// alice's vault holding only its rent; alice and bob, each holding `funds`, deposit and
/// withdraw, bob also as an unsigned alice. States that only alice's signature takes from the
/// vault and bob never gains; returns the spec and `[alice, bob, vault, program]`.
fn vault_spec(amounts: Option<&[u32]>, funds: u64) -> (Spec<Accounts>, [Pubkey; 4]) {
    let keys @ [alice, bob, vault, program] =
        ["alice", "bob", "vault", "vault_program"].map(address);
    let svm = Svm::default().program(&program, "pinocchio_vault").rent();
    let mut vault_account = Account::new(VAULT_RENT, 32, &program);
    vault_account.data = alice.to_bytes().to_vec();
    let (system, system_account) = system_program();
    let deposit = move |from| {
        move |amount| {
            let metas = vec![
                AccountMeta::new(from, true),
                AccountMeta::new(vault, false),
                AccountMeta::new_readonly(system, false),
            ];
            call(program, DEPOSIT, amount, metas)
        }
    };
    let withdraw = move |to, signed| {
        move |amount| {
            let metas = vec![AccountMeta::new(to, signed), AccountMeta::new(vault, false)];
            call(program, WITHDRAW, amount, metas)
        }
    };
    let spec = spec(Accounts(vec![
        (alice, wallet(funds)),
        (bob, wallet(funds)),
        (vault, vault_account),
        (system, system_account),
    ]))
    .trusting(svm.trusted());
    let spec = act(
        spec,
        amounts,
        "alice deposits",
        svm.instruction(deposit(alice)),
    );
    let spec = act(spec, amounts, "bob deposits", svm.instruction(deposit(bob)));
    let spec = act(
        spec,
        amounts,
        "alice withdraws",
        svm.instruction(withdraw(alice, true)),
    );
    let spec = act(
        spec,
        amounts,
        "bob withdraws",
        svm.instruction(withdraw(bob, true)),
    );
    let unsigned = svm.instruction(withdraw(alice, false));
    let spec = act(spec, amounts, "bob withdraws as alice unsigned", unsigned)
        .step_theorem(
            "only a signed alice takes from the vault",
            move |before, label, after| {
                after.get(&vault).lamports >= before.get(&vault).lamports
                    || label.starts_with("alice withdraws(")
            },
        )
        .theorem("bob never gains", move |s| s.get(&bob).lamports <= funds);
    (spec, keys)
}

/// The induction-proved lamport model (same start, same `transfer`) at the listed amounts:
/// what `.refines` compares the program against.
fn listed_lamport_model(amounts: &[u32]) -> Spec<Lamports> {
    let transfers = amounts.iter().flat_map(|&n| {
        [
            Transfer::AliceDeposits(n),
            Transfer::BobDeposits(n),
            Transfer::AliceWithdraws(n),
        ]
    });
    spec(start()).action("transfer", transfers.collect::<Vec<_>>(), transfer)
}

/// Only alice's signed withdrawal takes from her vault, and no order of calls mints or burns.
#[gentzen::theorem(by = decide)]
fn only_the_owner_withdraws() -> Spec<Accounts> {
    let (spec, [alice, bob, vault, program]) = vault_spec(Some(&[1, 5]), WALLET);
    spec.theorem("lamports conserved", move |s| {
        let total: u64 = [alice, bob, vault]
            .iter()
            .map(|key| s.get(key).lamports)
            .sum();
        total == 2 * WALLET + VAULT_RENT
    })
    .theorem("vault stays alice's", move |s| {
        let vault = s.get(&vault);
        vault.owner == program && vault.data == alice.to_bytes()
    })
    // The program moves lamports only as the model does, which induction proves safe.
    .refines(
        "moves lamports like the model",
        listed_lamport_model(&[1, 5]),
        move |s| Lamports {
            alice: s.get(&alice).lamports,
            bob: s.get(&bob).lamports,
            vault: s.get(&vault).lamports,
        },
    )
    // Every theorem above also holds if no call ever succeeds, e.g. with a stale .so.
    .reachable("alice can withdraw", |_, label, _| {
        label.starts_with("alice withdraws(")
    })
}

/// For any amount, not just the listed ones, nobody but a signed alice takes from the vault.
#[gentzen::theorem(by = plausible, runs = 100)]
fn no_amount_lets_others_withdraw() -> Spec<Accounts> {
    vault_spec(None, SOL).0
}
