//! Perturbed (`good_*`) and buggy (`bug_*`) copies of `token_vault` for the prove tactic bar.
//! Dropped into a scratch copy of rust-core by packages/prove tests; never compiled into rust-core itself.
use crate::token_vault::{Vault, VaultError, Withdrawn};
use crate::Pubkey;

/// Renamed variables, checks reordered (amount, signer, locked), unchecked `-` after the guard.
pub fn good_withdraw_reordered(state: Vault, who: Pubkey, amt: u64) -> Result<Withdrawn, VaultError> {
    if amt > state.balance {
        return Err(VaultError::InsufficientFunds);
    }
    if who != state.authority {
        return Err(VaultError::Unauthorized);
    }
    if state.locked {
        return Err(VaultError::VaultLocked);
    }
    let remaining = state.balance - amt;
    Ok(Withdrawn { vault: Vault { balance: remaining, ..state }, paid: amt })
}

/// Extra zero-amount early return and a `match` on `checked_sub`.
pub fn good_withdraw_match(v: Vault, signer: Pubkey, amount: u64) -> Result<Withdrawn, VaultError> {
    if v.locked {
        return Err(VaultError::VaultLocked);
    }
    if signer != v.authority {
        return Err(VaultError::Unauthorized);
    }
    if amount == 0 {
        return Ok(Withdrawn { vault: v, paid: 0 });
    }
    match v.balance.checked_sub(amount) {
        Some(balance) => Ok(Withdrawn { vault: Vault { balance, ..v }, paid: amount }),
        None => Err(VaultError::InsufficientFunds),
    }
}

/// Guards folded into one boolean, mutable local, single error variant.
pub fn good_withdraw_folded(v: Vault, signer: Pubkey, amount: u64) -> Result<Withdrawn, VaultError> {
    let ok = !v.locked && signer == v.authority && amount <= v.balance;
    if !ok {
        return Err(VaultError::Unauthorized);
    }
    let mut out = v;
    out.balance -= amount;
    Ok(Withdrawn { vault: out, paid: amount })
}

/// BUG: signer check removed.
pub fn bug_withdraw_no_signer(v: Vault, _signer: Pubkey, amount: u64) -> Result<Withdrawn, VaultError> {
    if v.locked {
        return Err(VaultError::VaultLocked);
    }
    if amount > v.balance {
        return Err(VaultError::InsufficientFunds);
    }
    Ok(Withdrawn { vault: Vault { balance: v.balance - amount, ..v }, paid: amount })
}

/// BUG: pays `amount` but debits only half of it.
pub fn bug_withdraw_wrong_debit(v: Vault, signer: Pubkey, amount: u64) -> Result<Withdrawn, VaultError> {
    if v.locked {
        return Err(VaultError::VaultLocked);
    }
    if signer != v.authority {
        return Err(VaultError::Unauthorized);
    }
    if amount > v.balance {
        return Err(VaultError::InsufficientFunds);
    }
    Ok(Withdrawn { vault: Vault { balance: v.balance - amount / 2, ..v }, paid: amount })
}

/// `match` on `checked_add`.
pub fn good_deposit_match(v: Vault, amount: u64) -> Result<Vault, VaultError> {
    match v.balance.checked_add(amount) {
        Some(balance) => Ok(Vault { balance, ..v }),
        None => Err(VaultError::BalanceOverflow),
    }
}

/// Explicit headroom check, then unchecked `+`.
pub fn good_deposit_headroom(v: Vault, amount: u64) -> Result<Vault, VaultError> {
    if amount > u64::MAX - v.balance {
        return Err(VaultError::BalanceOverflow);
    }
    let mut out = v;
    out.balance = v.balance + amount;
    Ok(out)
}

/// BUG: a deposit clears the lock flag.
pub fn bug_deposit_unlocks(v: Vault, amount: u64) -> Result<Vault, VaultError> {
    let balance = v.balance.checked_add(amount).ok_or(VaultError::BalanceOverflow)?;
    Ok(Vault { balance, locked: false, ..v })
}

/// BUG: skims 1% of every deposit.
pub fn bug_deposit_short_credit(v: Vault, amount: u64) -> Result<Vault, VaultError> {
    let credited = amount - amount / 100;
    let balance = v.balance.checked_add(credited).ok_or(VaultError::BalanceOverflow)?;
    Ok(Vault { balance, ..v })
}
