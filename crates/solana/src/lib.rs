//! Theorems about Solana programs. Each instruction runs on a real SVM under instruction-level
//! runtime rules (signers, ownership, lamport balance), with a fixed clock; rent only with
//! `Svm::rent()`, no fees or compute limits.

use std::fmt::{self, Debug};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use mollusk_svm::Mollusk;
pub use solana_account::Account;
pub use solana_instruction::{AccountMeta, Instruction};
pub use solana_instruction_error::InstructionError;
pub use solana_pubkey::Pubkey;
pub use solana_transaction_error::TransactionError;

/// Every account a spec tracks: the model state. An instruction naming an untracked
/// account (other than the program itself) panics, CPI targets and sysvars included.
#[derive(Clone, PartialEq, Eq)]
pub struct Accounts(pub Vec<(Pubkey, Account)>);

/// A fixed address that carries `name`, so traces print `alice: 9` instead of base58,
/// and the same theorem gets the same addresses on every run.
pub fn address(name: &str) -> Pubkey {
    assert!(
        matches!(name.len(), 1..=32) && name.bytes().all(|b| b.is_ascii_graphic()),
        "address name `{name}`: 1-32 visible ASCII characters"
    );
    let mut bytes = [0; 32];
    bytes[..name.len()].copy_from_slice(name.as_bytes());
    Pubkey::new_from_array(bytes)
}

/// The system program's account; track it when a program calls the system program (CPI).
pub fn system_program() -> (Pubkey, Account) {
    mollusk_svm::program::keyed_account_for_system_program()
}

/// The name an `address` carries, `system` for the system program, else base58.
fn label(key: &Pubkey) -> String {
    let bytes = key.to_bytes();
    let len = bytes.iter().position(|b| *b == 0).unwrap_or(bytes.len());
    match bytes.split_at(len) {
        (_, rest) if rest.iter().any(|b| *b != 0) => key.to_string(),
        ([], _) => "system".to_owned(),
        (name, _) if name.iter().all(u8::is_ascii_graphic) => {
            String::from_utf8_lossy(name).into_owned()
        }
        _ => key.to_string(),
    }
}

/// `alice: 9 · vault: 2 (8 bytes 2a00…, owner program)`; data and owner only when not a plain wallet.
impl Debug for Accounts {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (at, (key, account)) in self.0.iter().enumerate() {
            let separator = if at == 0 { "" } else { " · " };
            write!(f, "{separator}{}: {}", label(key), account.lamports)?;
            if !account.data.is_empty() || account.owner != Pubkey::default() {
                // The first 16 bytes, so a trace shows what an instruction wrote.
                write!(f, " ({} bytes", account.data.len())?;
                if !account.data.is_empty() {
                    f.write_str(" ")?;
                }
                for byte in account.data.iter().take(16) {
                    write!(f, "{byte:02x}")?;
                }
                if account.data.len() > 16 {
                    f.write_str("…")?;
                }
                write!(f, ", owner {})", label(&account.owner))?;
            }
        }
        Ok(())
    }
}

impl Accounts {
    /// Panics on an untracked key, which is a mistake in the theorem.
    pub fn get(&self, key: &Pubkey) -> &Account {
        let found = self.0.iter().find(|(k, _)| k == key);
        &found
            .unwrap_or_else(|| panic!("account {key} is not tracked"))
            .1
    }
}

impl Hash for Accounts {
    fn hash<H: Hasher>(&self, state: &mut H) {
        for (key, a) in &self.0 {
            (
                key,
                a.lamports,
                &a.data,
                &a.owner,
                a.executable,
                a.rent_epoch,
            )
                .hash(state);
        }
    }
}

/// A Solana VM with the builtin programs (system, loaders) loaded; add yours with `.program()`.
pub struct Svm {
    mollusk: Rc<Mollusk>,
    /// Whether a step may leave an account newly rent-paying; see `rent()`.
    rent: bool,
    /// The `.so` files loaded by `program()`, for `trusted()`.
    programs: Vec<String>,
}

impl Default for Svm {
    fn default() -> Self {
        let svm = Mollusk::default();
        // Must follow `Mollusk::default()`, which turns on global debug logs; `RUST_LOG` overrides.
        solana_logger::setup_with_default("off");
        Self {
            mollusk: Rc::new(svm),
            rent: false,
            programs: Vec::new(),
        }
    }
}

impl Debug for Svm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Svm").finish_non_exhaustive()
    }
}

impl Svm {
    /// Loads `<name>.so` from `tests/fixtures`, `$SBF_OUT_DIR` or the working directory.
    pub fn program(mut self, id: &Pubkey, name: &str) -> Self {
        Rc::get_mut(&mut self.mollusk)
            .expect("`.program()` must come before `.instruction()`")
            .add_program(id, name);
        self.programs.push(format!("{name}.so"));
        self
    }

    /// What its verdicts rely on, for `Spec::trusting`: the mollusk SVM, with its builtin programs, and
    /// every loaded `.so`, which the theorems test as compiled, not as written.
    pub fn trusted(&self) -> String {
        let mut trusted = vec!["the mollusk SVM".to_owned()];
        trusted.extend(self.programs.iter().cloned());
        trusted.join(", ")
    }

    /// Rejects a step that leaves an account rent-paying, unless it already was and kept its
    /// size without gaining lamports: the runtime's rule behind `InsufficientFundsForRent`.
    /// Call it before `.instruction()`; actions built earlier keep the old setting.
    pub fn rent(mut self) -> Self {
        self.rent = true;
        self
    }

    /// A `Spec::action` that executes `build(arg)`; an instruction that fails is not enabled.
    /// Wrong signers or metas disable it everywhere, so a low `checked` state count is a red flag.
    pub fn instruction<A>(
        &self,
        build: impl Fn(A) -> Instruction + 'static,
    ) -> impl Fn(&mut Accounts, A) -> Result<(), InstructionError> + 'static {
        let (svm, rent) = (Rc::clone(&self.mollusk), self.rent);
        move |accounts, arg| {
            let result = svm.process_instruction(&build(arg), &accounts.0);
            result.raw_result?;
            if rent && rent_breaks(&svm, &accounts.0, &result.resulting_accounts).is_some() {
                return Err(InstructionError::InsufficientFunds);
            }
            accounts.0 = result.resulting_accounts;
            Ok(())
        }
    }

    /// A `Spec::action` that executes `build(arg)` as one transaction paid (and so signed) by
    /// `payer`: signer and writable flags combine across its instructions, and all of them
    /// apply or none does.
    pub fn transaction<A>(
        &self,
        payer: Pubkey,
        build: impl Fn(A) -> Vec<Instruction> + 'static,
    ) -> impl Fn(&mut Accounts, A) -> Result<(), TransactionError> + 'static {
        let (svm, rent) = (Rc::clone(&self.mollusk), self.rent);
        move |accounts, arg| {
            let result =
                svm.process_transaction_instructions(&build(arg), &accounts.0, Some(&payer));
            result.raw_result?;
            if let Some(at) = rent
                .then(|| rent_breaks(&svm, &accounts.0, &result.resulting_accounts))
                .flatten()
            {
                let account_index = u8::try_from(at).unwrap_or(u8::MAX);
                return Err(TransactionError::InsufficientFundsForRent { account_index });
            }
            accounts.0 = result.resulting_accounts;
            Ok(())
        }
    }
}

/// Burns whatever it receives, so the runtime lets it hold any balance.
const INCINERATOR: Pubkey = Pubkey::from_str_const("1nc1nerator11111111111111111111111111111111");

#[derive(PartialEq)]
enum RentState {
    Uninitialized,
    Paying { lamports: u64, size: usize },
    Exempt,
}

/// The first account in `after` whose step from `before` breaks Agave's rent-state rule
/// (`solana-svm` `rent_calculator`), with SIMD-0392 as the VM's feature set has it.
fn rent_breaks(
    svm: &Mollusk,
    before: &[(Pubkey, Account)],
    after: &[(Pubkey, Account)],
) -> Option<usize> {
    let relax = svm.feature_set.relax_post_exec_min_balance_check;
    let state = |a: &Account| match a.lamports {
        0 => RentState::Uninitialized,
        l if l >= svm.sysvars.rent.minimum_balance(a.data.len()) => RentState::Exempt,
        lamports => RentState::Paying {
            lamports,
            size: a.data.len(),
        },
    };
    after.iter().position(|(key, post)| {
        let pre = before.iter().find(|(k, _)| k == key).map(|(_, a)| a);
        // Under SIMD-0392 an account is never rent-paying before a transaction.
        let pre_state = match pre.map(state) {
            None => RentState::Uninitialized,
            Some(RentState::Paying { .. }) if relax => RentState::Exempt,
            Some(state) => state,
        };
        // ..and an exempt one may end below the minimum if it did not lose lamports.
        let pre_lamports = pre.map_or(0, |a| a.lamports);
        let post_state = match state(post) {
            RentState::Paying { .. }
                if relax && pre_state == RentState::Exempt && post.lamports >= pre_lamports =>
            {
                RentState::Exempt
            }
            state => state,
        };
        let allowed = match (&pre_state, post_state) {
            (_, RentState::Uninitialized | RentState::Exempt) => true,
            (
                RentState::Paying {
                    lamports: pre,
                    size: pre_size,
                },
                RentState::Paying { lamports, size },
            ) => size == *pre_size && lamports <= *pre,
            _ => false,
        };
        *key != INCINERATOR && !allowed
    })
}
