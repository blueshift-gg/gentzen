//! A lamport vault. Its data is the owner's address: anyone deposits, only that owner withdraws.
#![cfg_attr(target_os = "solana", no_std)]
#![cfg_attr(feature = "no-entrypoint", allow(dead_code))]

use pinocchio::{AccountView, Address, ProgramResult, error::ProgramError};
use pinocchio_system::instructions::Transfer;

// Off for crates that import the tags, else their `entrypoint` symbols clash at link time.
#[cfg(not(feature = "no-entrypoint"))]
mod entrypoint {
    pinocchio::program_entrypoint!(super::process_instruction);
    pinocchio::no_allocator!();
    pinocchio::nostd_panic_handler!();
}

pub const DEPOSIT: u8 = 0;
pub const WITHDRAW: u8 = 1;

/// Instruction data: a tag (`DEPOSIT` or `WITHDRAW`), then `amount: u64` little-endian.
fn process_instruction(
    program_id: &Address,
    accounts: &mut [AccountView],
    data: &[u8],
) -> ProgramResult {
    let (&tag, amount) = data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    let amount = u64::from_le_bytes(
        amount
            .try_into()
            .map_err(|_| ProgramError::InvalidInstructionData)?,
    );
    match (tag, accounts) {
        // [depositor (signer), vault, system program]; the system program checks the signature.
        (DEPOSIT, [depositor, vault, _system]) => Transfer {
            from: depositor,
            to: vault,
            lamports: amount,
        }
        .invoke(),
        // [owner (signer), vault]
        (WITHDRAW, [owner, vault]) => withdraw(program_id, owner, vault, amount),
        (DEPOSIT | WITHDRAW, _) => Err(ProgramError::NotEnoughAccountKeys),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

fn withdraw(
    program_id: &Address,
    owner: &mut AccountView,
    vault: &mut AccountView,
    amount: u64,
) -> ProgramResult {
    if !vault.owned_by(program_id) {
        return Err(ProgramError::IllegalOwner);
    }
    if !owner.is_signer() || *vault.try_borrow()? != *owner.address().as_ref() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let left = vault
        .lamports()
        .checked_sub(amount)
        .ok_or(ProgramError::InsufficientFunds)?;
    let paid = owner
        .lamports()
        .checked_add(amount)
        .ok_or(ProgramError::ArithmeticOverflow)?;
    vault.set_lamports(left);
    owner.set_lamports(paid);
    Ok(())
}
