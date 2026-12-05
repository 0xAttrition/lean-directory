//! B5-1 fixture: a zero-dependency shim of Solana's `AccountInfo` and a lamport transfer handler.
//!
//! Trust boundary: `svm-transfer.transfer-lamports` proves Rust written against this shim, where an account is a
//! plain struct passed as `&mut`. It says nothing about the real `solana_program::AccountInfo`, whose lamports
//! sit behind `Rc<RefCell<&mut u64>>`: Aeneas erases writes through `RefCell` (docs/plan/prove-upgrades/SPIKE-B5.md),
//! so the real type cannot be proven this way today. The adapter from real `AccountInfo`s onto the shim is unproven.
pub type Pubkey = [u8; 32];

pub enum ProgramError {
    MissingRequiredSignature,
    IncorrectProgramId,
    InvalidArgument,
    InsufficientFunds,
    ArithmeticOverflow,
}

pub type ProgramResult = Result<(), ProgramError>;

pub struct AccountInfo {
    pub key: Pubkey,
    pub owner: Pubkey,
    pub lamports: u64,
    pub is_signer: bool,
    pub is_writable: bool,
    pub executable: bool,
}

pub fn transfer_lamports(from: &mut AccountInfo, to: &mut AccountInfo, amount: u64, program_id: &Pubkey) -> ProgramResult {
    if !from.is_signer {
        return Err(ProgramError::MissingRequiredSignature);
    }
    if !from.is_writable || !to.is_writable {
        return Err(ProgramError::InvalidArgument);
    }
    // The runtime refuses lamport changes on executable accounts; the shim has no runtime, so the handler checks.
    if from.executable || to.executable {
        return Err(ProgramError::InvalidArgument);
    }
    if from.owner != *program_id {
        return Err(ProgramError::IncorrectProgramId);
    }
    if from.key == to.key {
        return Err(ProgramError::InvalidArgument);
    }
    // Check both sides before writing, so an Err leaves both accounts untouched.
    let new_from = from.lamports.checked_sub(amount).ok_or(ProgramError::InsufficientFunds)?;
    let new_to = to.lamports.checked_add(amount).ok_or(ProgramError::ArithmeticOverflow)?;
    from.lamports = new_from;
    to.lamports = new_to;
    Ok(())
}

pub mod mutants;
