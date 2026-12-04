//! Lean: `VaultSpecs.TokenVault`.
use crate::Pubkey;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vault {
    pub authority: Pubkey,
    pub balance: u64,
    pub locked: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VaultError {
    VaultLocked,
    Unauthorized,
    InsufficientFunds,
    BalanceOverflow,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Withdrawn {
    pub vault: Vault,
    pub paid: u64,
}

/// Credit `amount`. Lean: `VaultSpecs.TokenVault.deposit`; errors only when the balance would pass `u64::MAX`.
pub fn deposit(v: Vault, amount: u64) -> Result<Vault, VaultError> {
    let balance = v.balance.checked_add(amount).ok_or(VaultError::BalanceOverflow)?;
    Ok(Vault { balance, ..v })
}

/// Authority-gated withdrawal. Lean: `VaultSpecs.TokenVault.withdraw`.
pub fn withdraw(v: Vault, signer: Pubkey, amount: u64) -> Result<Withdrawn, VaultError> {
    if v.locked {
        return Err(VaultError::VaultLocked);
    }
    if signer != v.authority {
        return Err(VaultError::Unauthorized);
    }
    let balance = v.balance.checked_sub(amount).ok_or(VaultError::InsufficientFunds)?;
    Ok(Withdrawn { vault: Vault { balance, ..v }, paid: amount })
}

/// Freeze the vault. Lean: `VaultSpecs.TokenVault.lock`.
pub fn lock(v: Vault, signer: Pubkey) -> Result<Vault, VaultError> {
    if signer != v.authority {
        return Err(VaultError::Unauthorized);
    }
    Ok(Vault { locked: true, ..v })
}

#[cfg(test)]
mod tests {
    use super::*;
    const A: Pubkey = [7; 32];
    const B: Pubkey = [9; 32];

    fn vault(balance: u64, locked: bool) -> Vault {
        Vault { authority: A, balance, locked }
    }

    #[test]
    fn withdraw_guards_and_debit() {
        assert_eq!(withdraw(vault(10, true), A, 1), Err(VaultError::VaultLocked));
        assert_eq!(withdraw(vault(10, false), B, 1), Err(VaultError::Unauthorized));
        assert_eq!(withdraw(vault(10, false), A, 11), Err(VaultError::InsufficientFunds));
        assert_eq!(withdraw(vault(10, false), A, 4), Ok(Withdrawn { vault: vault(6, false), paid: 4 }));
    }

    #[test]
    fn deposit_and_lock() {
        assert_eq!(deposit(vault(1, false), 2), Ok(vault(3, false)));
        assert_eq!(deposit(vault(u64::MAX, false), 1), Err(VaultError::BalanceOverflow));
        assert_eq!(lock(vault(1, false), B), Err(VaultError::Unauthorized));
        assert_eq!(lock(vault(1, false), A), Ok(vault(1, true)));
    }
}
