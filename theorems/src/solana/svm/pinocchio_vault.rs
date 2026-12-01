//! The vault program (`theorems/programs/pinocchio-vault`) on a real SVM, with rent enforced.
//! Run `scripts/build-programs.sh` after changing the program: these load `tests/fixtures/*.so`.

use gentzen::{Spec, check};
use gentzen_solana::{
    Account, AccountMeta, Accounts, Instruction, InstructionError, Pubkey, Svm, address,
    system_program,
};
use pinocchio_vault::{DEPOSIT, WITHDRAW};
use solana_system_interface::program::ID as SYSTEM;

/// `Rent::default().minimum_balance(0)` plus 10: rent lets a wallet spend only 10 lamports,
/// which keeps the states `decide` must visit few.
const WALLET: u64 = 890_880 + 10;
/// Random walks draw any `u32` amount, so their wallets must afford many of them.
const SOL: u64 = 1_000_000_000;
/// `Rent::default().minimum_balance(32)`: the vault starts with its rent and nothing to withdraw.
const VAULT_RENT: u64 = 1_113_600;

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

/// alice's vault holding only its rent; alice and bob, each holding `wallet`, deposit and
/// withdraw, bob also as an unsigned alice. Returns the spec and `[alice, bob, vault, program]`.
fn vault_spec(amounts: Option<&[u32]>, wallet: u64) -> (Spec<Accounts>, [Pubkey; 4]) {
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
    let spec = check(Accounts(vec![
        (alice, Account::new(wallet, 0, &SYSTEM)),
        (bob, Account::new(wallet, 0, &SYSTEM)),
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
    let spec = act(spec, amounts, "bob withdraws as alice unsigned", unsigned);
    (spec, keys)
}

/// Only alice's signed withdrawal takes from her vault, and no order of calls mints or burns.
#[gentzen::theorem(by = decide)]
fn only_the_owner_withdraws() -> Spec<Accounts> {
    let (spec, [alice, bob, vault, program]) = vault_spec(Some(&[1, 5]), WALLET);
    spec.step_theorem(
        "only a signed alice takes from the vault",
        move |before, label, after| {
            after.get(&vault).lamports >= before.get(&vault).lamports
                || label.starts_with("alice withdraws(")
        },
    )
    .theorem("bob never gains", move |s| s.get(&bob).lamports <= WALLET)
    .theorem("lamports conserved", move |s| {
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
    // Every theorem above also holds if no call ever succeeds, e.g. with a stale .so.
    .reachable("alice can withdraw", |_, label, _| {
        label.starts_with("alice withdraws(")
    })
}

/// For any amount, not just the listed ones, nobody but a signed alice takes from the vault.
#[gentzen::theorem(by = plausible, runs = 100)]
fn no_amount_lets_others_withdraw() -> Spec<Accounts> {
    let (spec, [_, bob, vault, _]) = vault_spec(None, SOL);
    spec.step_theorem(
        "only a signed alice takes from the vault",
        move |before, label, after| {
            after.get(&vault).lamports >= before.get(&vault).lamports
                || label.starts_with("alice withdraws(")
        },
    )
    .theorem("bob never gains", move |s| s.get(&bob).lamports <= SOL)
}
