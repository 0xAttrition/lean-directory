//! Perturbed (`good_*`) and buggy (`bug_*`) copies of `timelock_vault::claim` for the prove tactic bar.
use crate::timelock_vault::{Claimed, TimeLock, TimeLockError};
use crate::Pubkey;

/// Vesting inlined, signer checked first, headroom check instead of `checked_add`.
pub fn good_claim_inline(v: TimeLock, who: Pubkey, slot: u64, amount: u64) -> Result<Claimed, TimeLockError> {
    if who != v.beneficiary {
        return Err(TimeLockError::UnauthorizedBeneficiary);
    }
    if slot < v.cliff_slot {
        return Err(TimeLockError::CliffNotReached);
    }
    let vested = if slot <= v.start_slot {
        0
    } else if slot >= v.end_slot {
        v.total_allocation
    } else {
        ((v.total_allocation as u128) * ((slot - v.start_slot) as u128) / ((v.end_slot - v.start_slot) as u128)) as u64
    };
    if amount > u64::MAX - v.claimed {
        return Err(TimeLockError::MathOverflow);
    }
    if v.claimed + amount > vested {
        return Err(TimeLockError::ExceedsVested);
    }
    let mut next = v;
    next.claimed += amount;
    Ok(Claimed { vault: next, paid: amount })
}

/// Remaining-allowance form: compares `amount` with `vested - claimed`.
pub fn good_claim_remaining(v: TimeLock, signer: Pubkey, slot: u64, amount: u64) -> Result<Claimed, TimeLockError> {
    if slot < v.cliff_slot || signer != v.beneficiary {
        return Err(TimeLockError::CliffNotReached);
    }
    let vested = crate::timelock_vault::linear_vested(v, slot);
    let remaining = match vested.checked_sub(v.claimed) {
        Some(r) => r,
        None => return Err(TimeLockError::ExceedsVested),
    };
    if amount > remaining {
        return Err(TimeLockError::ExceedsVested);
    }
    Ok(Claimed { vault: TimeLock { claimed: v.claimed + amount, ..v }, paid: amount })
}

/// BUG: no cliff check, so vested tokens can be claimed before the cliff.
pub fn bug_claim_before_cliff(v: TimeLock, signer: Pubkey, slot: u64, amount: u64) -> Result<Claimed, TimeLockError> {
    if signer != v.beneficiary {
        return Err(TimeLockError::UnauthorizedBeneficiary);
    }
    let vested = crate::timelock_vault::linear_vested(v, slot);
    let claimed = v.claimed.checked_add(amount).ok_or(TimeLockError::MathOverflow)?;
    if claimed > vested {
        return Err(TimeLockError::ExceedsVested);
    }
    Ok(Claimed { vault: TimeLock { claimed, ..v }, paid: amount })
}

/// BUG: compares `amount` alone with the vested total, ignoring what was already claimed.
pub fn bug_claim_ignores_claimed(v: TimeLock, signer: Pubkey, slot: u64, amount: u64) -> Result<Claimed, TimeLockError> {
    if slot < v.cliff_slot {
        return Err(TimeLockError::CliffNotReached);
    }
    if signer != v.beneficiary {
        return Err(TimeLockError::UnauthorizedBeneficiary);
    }
    let vested = crate::timelock_vault::linear_vested(v, slot);
    if amount > vested {
        return Err(TimeLockError::ExceedsVested);
    }
    let claimed = v.claimed.checked_add(amount).ok_or(TimeLockError::MathOverflow)?;
    Ok(Claimed { vault: TimeLock { claimed, ..v }, paid: amount })
}

/// BUG: vests from slot 0 instead of `start_slot` (the audit finding).
pub fn bug_claim_vests_from_zero(v: TimeLock, signer: Pubkey, slot: u64, amount: u64) -> Result<Claimed, TimeLockError> {
    if slot < v.cliff_slot {
        return Err(TimeLockError::CliffNotReached);
    }
    if signer != v.beneficiary {
        return Err(TimeLockError::UnauthorizedBeneficiary);
    }
    let vested = if slot >= v.end_slot {
        v.total_allocation
    } else {
        ((v.total_allocation as u128) * (slot as u128) / (v.end_slot as u128)) as u64
    };
    let claimed = v.claimed.checked_add(amount).ok_or(TimeLockError::MathOverflow)?;
    if claimed > vested {
        return Err(TimeLockError::ExceedsVested);
    }
    Ok(Claimed { vault: TimeLock { claimed, ..v }, paid: amount })
}
