//! Lean: `VaultSpecs.TimeLockVault`.
use crate::Pubkey;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TimeLock {
    pub beneficiary: Pubkey,
    pub authority: Pubkey,
    pub total_allocation: u64,
    pub claimed: u64,
    pub cliff_slot: u64,
    pub end_slot: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimeLockError {
    InvalidSchedule,
    CliffNotReached,
    UnauthorizedBeneficiary,
    ExceedsVested,
    MathOverflow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Claimed {
    pub vault: TimeLock,
    pub paid: u64,
}

/// New schedule with nothing claimed. Rejects `cliff_slot > end_slot`.
pub fn initialize(
    beneficiary: Pubkey,
    authority: Pubkey,
    total_allocation: u64,
    cliff_slot: u64,
    end_slot: u64,
) -> Result<TimeLock, TimeLockError> {
    if cliff_slot > end_slot {
        return Err(TimeLockError::InvalidSchedule);
    }
    Ok(TimeLock { beneficiary, authority, total_allocation, claimed: 0, cliff_slot, end_slot })
}

/// Linear vesting from slot 0 to `end_slot`, capped at the allocation. Lean: `VaultSpecs.TimeLockVault.linearVested`.
pub fn linear_vested(v: TimeLock, current_slot: u64) -> u64 {
    if current_slot >= v.end_slot {
        return v.total_allocation;
    }
    // u64 * u64 always fits u128, and current_slot < end_slot keeps the quotient <= total_allocation.
    ((v.total_allocation as u128) * (current_slot as u128) / (v.end_slot as u128)) as u64
}

/// Beneficiary-gated claim after the cliff. Lean: `VaultSpecs.TimeLockVault.claim`.
pub fn claim(v: TimeLock, signer: Pubkey, current_slot: u64, amount: u64) -> Result<Claimed, TimeLockError> {
    if current_slot < v.cliff_slot {
        return Err(TimeLockError::CliffNotReached);
    }
    if signer != v.beneficiary {
        return Err(TimeLockError::UnauthorizedBeneficiary);
    }
    let vested = linear_vested(v, current_slot);
    let claimed = v.claimed.checked_add(amount).ok_or(TimeLockError::MathOverflow)?;
    if claimed > vested {
        return Err(TimeLockError::ExceedsVested);
    }
    Ok(Claimed { vault: TimeLock { claimed, ..v }, paid: amount })
}

#[cfg(test)]
mod tests {
    use super::*;
    const BEN: Pubkey = [3; 32];
    const AUTH: Pubkey = [4; 32];

    fn lock() -> TimeLock {
        initialize(BEN, AUTH, 1_000, 100, 1_000).unwrap()
    }

    #[test]
    fn vesting_curve() {
        assert_eq!(linear_vested(lock(), 500), 500);
        assert_eq!(linear_vested(lock(), 5_000), 1_000);
        let big = TimeLock { total_allocation: u64::MAX, end_slot: u64::MAX, ..lock() };
        assert_eq!(linear_vested(big, u64::MAX - 1), u64::MAX - 1);
    }

    #[test]
    fn claim_guards() {
        assert_eq!(initialize(BEN, AUTH, 1, 5, 4), Err(TimeLockError::InvalidSchedule));
        assert_eq!(claim(lock(), BEN, 99, 0), Err(TimeLockError::CliffNotReached));
        assert_eq!(claim(lock(), AUTH, 500, 1), Err(TimeLockError::UnauthorizedBeneficiary));
        assert_eq!(claim(lock(), BEN, 500, 501), Err(TimeLockError::ExceedsVested));
        let c = claim(lock(), BEN, 500, 200).unwrap();
        assert_eq!((c.vault.claimed, c.paid), (200, 200));
        let full = TimeLock { claimed: u64::MAX, ..lock() };
        assert_eq!(claim(full, BEN, 500, 1), Err(TimeLockError::MathOverflow));
    }
}
