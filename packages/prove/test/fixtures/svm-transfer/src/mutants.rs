//! Buggy copies of `transfer_lamports`, one bug each. Each must fail `svm-transfer.transfer-lamports`
//! (`--spec svm-transfer.transfer-lamports=mutants::<name>`) on a clause of the statement.
use crate::{AccountInfo, ProgramError, ProgramResult, Pubkey};

/// Credits `to` but never debits `from`: mints lamports.
pub fn no_debit(from: &mut AccountInfo, to: &mut AccountInfo, amount: u64, program_id: &Pubkey) -> ProgramResult {
    if !from.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !from.is_writable || !to.is_writable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.executable || to.executable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.owner != *program_id {
        return Err(ProgramError::IncorrectProgramId);
    }
    if from.key == to.key {
        return Err(ProgramError::InvalidArgument);
    }
    let _new_from = from.lamports.checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
    let new_to = to.lamports.checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
    to.lamports = new_to;
    Ok(())
}

/// Never checks that `from` signed.
pub fn no_signer_check(from: &mut AccountInfo, to: &mut AccountInfo, amount: u64, program_id: &Pubkey) -> ProgramResult {
    if !from.is_writable || !to.is_writable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.executable || to.executable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.owner != *program_id {
        return Err(ProgramError::IncorrectProgramId);
    }
    if from.key == to.key {
        return Err(ProgramError::InvalidArgument);
    }
    let new_from = from.lamports.checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
    let new_to = to.lamports.checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
    from.lamports = new_from;
    to.lamports = new_to;
    Ok(())
}

/// Accepts `from.key == to.key`. On chain both would be the same account, so the credit
/// overwrites the debit and the balance grows by `amount`.
pub fn self_transfer(from: &mut AccountInfo, to: &mut AccountInfo, amount: u64, program_id: &Pubkey) -> ProgramResult {
    if !from.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !from.is_writable || !to.is_writable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.executable || to.executable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.owner != *program_id {
        return Err(ProgramError::IncorrectProgramId);
    }
    let new_from = from.lamports.checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
    let new_to = to.lamports.checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
    from.lamports = new_from;
    to.lamports = new_to;
    Ok(())
}

/// Balance guard off by one: refuses to transfer the whole balance (`>=` where `>` is meant).
pub fn off_by_one(from: &mut AccountInfo, to: &mut AccountInfo, amount: u64, program_id: &Pubkey) -> ProgramResult {
    if !from.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !from.is_writable || !to.is_writable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.executable || to.executable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.owner != *program_id {
        return Err(ProgramError::IncorrectProgramId);
    }
    if from.key == to.key {
        return Err(ProgramError::InvalidArgument);
    }
    if amount >= from.lamports {
        return Err(ProgramError::InsufficientFunds);
    }
    let new_to = to.lamports.checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
    from.lamports -= amount;
    to.lamports = new_to;
    Ok(())
}
