//! Theorems about Solana programs. Each instruction runs on a real SVM under instruction-level
//! runtime rules (signers, ownership, lamport balance); no transaction rent checks, fixed clock.

use std::fmt::{self, Debug};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use mollusk_svm::Mollusk;
pub use solana_account::Account;
pub use solana_instruction::Instruction;
pub use solana_instruction_error::InstructionError;
pub use solana_pubkey::Pubkey;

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
pub struct Svm(Rc<Mollusk>);

impl Default for Svm {
    fn default() -> Self {
        let svm = Mollusk::default();
        // Must follow `Mollusk::default()`, which turns on global debug logs; `RUST_LOG` overrides.
        solana_logger::setup_with_default("off");
        Self(Rc::new(svm))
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
        Rc::get_mut(&mut self.0)
            .expect("`.program()` must come before `.instruction()`")
            .add_program(id, name);
        self
    }

    /// A `Spec::action` that executes `build(arg)`; an instruction that fails is not enabled.
    /// Wrong signers or metas disable it everywhere, so a low `Proved` state count is a red flag.
    pub fn instruction<A>(
        &self,
        build: impl Fn(A) -> Instruction + 'static,
    ) -> impl Fn(&mut Accounts, A) -> Result<(), InstructionError> + 'static {
        let svm = Rc::clone(&self.0);
        move |accounts, arg| {
            let result = svm.process_instruction(&build(arg), &accounts.0);
            result.raw_result?;
            accounts.0 = result.resulting_accounts;
            Ok(())
        }
    }
}
