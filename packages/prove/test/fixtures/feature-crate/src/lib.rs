//! Test fixture: `withdraw` has a different body per feature set, so the receipt must follow the features.
//! With `signer-check` (the default) it refines `token-vault.withdraw`; without it anyone can withdraw.
pub type Pubkey = [u8; 32];

pub mod token_vault {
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

    pub fn deposit(v: Vault, amount: u64) -> Result<Vault, VaultError> {
        let balance = v.balance.checked_add(amount).ok_or(VaultError::BalanceOverflow)?;
        Ok(Vault { balance, ..v })
    }

    #[cfg(feature = "signer-check")]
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

    #[cfg(not(feature = "signer-check"))]
    pub fn withdraw(v: Vault, _signer: Pubkey, amount: u64) -> Result<Withdrawn, VaultError> {
        if v.locked {
            return Err(VaultError::VaultLocked);
        }
        let balance = v.balance.checked_sub(amount).ok_or(VaultError::InsufficientFunds)?;
        Ok(Withdrawn { vault: Vault { balance, ..v }, paid: amount })
    }
}
