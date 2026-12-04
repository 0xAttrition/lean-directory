use anchor_lang::prelude::*;
use anchor_lang::system_program::{self, Transfer};
use vault_specs_core::token_vault as logic;

declare_id!("Vau1t11111111111111111111111111111111111111");

/// Reference Anchor program corresponding to `VaultSpecs/TokenVault.lean` and `VaultSpecs/Traces.lean`.
/// Every guard and state change is computed by `vault_specs_core::token_vault`; handlers only map
/// accounts to core types and move lamports.
// @lean-theorem VaultSpecs.Traces.vault_trace_preserves_authority
// @lean-theorem VaultSpecs.Traces.vault_trace_conserves_solvency
// @lean-theorem VaultSpecs.Traces.vault_trace_lock_is_permanent
// @lean-theorem VaultSpecs.Traces.vault_trace_total_withdrawn_le_deposited
#[program]
pub mod token_vault {
    use super::*;

    /// Initialize a vault PDA controlled by `authority`.
    pub fn initialize(ctx: Context<Initialize>) -> Result<()> {
        let authority = ctx.accounts.authority.key();
        init_vault(&mut ctx.accounts.vault, authority);
        Ok(())
    }

    /// Permissionless deposit into the vault.
    // @lean-theorem VaultSpecs.TokenVault.deposit_preserves_authority
    // @lean-theorem VaultSpecs.TokenVault.deposit_then_withdraw_roundtrip
    pub fn deposit(ctx: Context<Deposit>, amount: u64) -> Result<()> {
        apply_deposit(&mut ctx.accounts.vault, amount)?;
        let cpi_ctx = CpiContext::new(
            ctx.accounts.system_program.to_account_info(),
            Transfer {
                from: ctx.accounts.depositor.to_account_info(),
                to: ctx.accounts.vault.to_account_info(),
            },
        );
        system_program::transfer(cpi_ctx, amount)
    }

    /// Authority-gated withdrawal from the vault.
    // @lean-theorem VaultSpecs.TokenVault.locked_vault_blocks_withdraw
    // @lean-theorem VaultSpecs.TokenVault.withdraw_requires_authority
    // @lean-theorem VaultSpecs.TokenVault.withdraw_never_overdraws
    // @lean-theorem VaultSpecs.TokenVault.withdraw_conserves_total
    pub fn withdraw(ctx: Context<Withdraw>, amount: u64) -> Result<()> {
        let signer = ctx.accounts.signer.key();
        let paid = apply_withdraw(&mut ctx.accounts.vault, signer, amount)?;

        let from = ctx.accounts.vault.to_account_info();
        let to = ctx.accounts.signer.to_account_info();
        **from.try_borrow_mut_lamports()? = from
            .lamports()
            .checked_sub(paid)
            .ok_or(ProgramError::ArithmeticOverflow)?;
        **to.try_borrow_mut_lamports()? = to
            .lamports()
            .checked_add(paid)
            .ok_or(ProgramError::ArithmeticOverflow)?;
        Ok(())
    }

    /// Emergency vault freeze callable only by `authority`.
    // @lean-theorem VaultSpecs.TokenVault.locked_vault_blocks_withdraw
    // @lean-theorem VaultSpecs.Traces.vault_trace_lock_is_permanent
    pub fn lock(ctx: Context<LockVault>) -> Result<()> {
        let authority = ctx.accounts.authority.key();
        apply_lock(&mut ctx.accounts.vault, authority)
    }
}

#[account]
pub struct VaultState {
    pub authority: Pubkey,
    pub balance: u64,
    pub locked: bool,
}

#[derive(Accounts)]
pub struct Initialize<'info> {
    #[account(init, payer = authority, space = 8 + 32 + 8 + 1)]
    pub vault: Account<'info, VaultState>,
    #[account(mut)]
    pub authority: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct Deposit<'info> {
    #[account(mut)]
    pub vault: Account<'info, VaultState>,
    #[account(mut)]
    pub depositor: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct Withdraw<'info> {
    #[account(mut)]
    pub vault: Account<'info, VaultState>,
    #[account(mut)]
    pub signer: Signer<'info>,
}

#[derive(Accounts)]
pub struct LockVault<'info> {
    #[account(mut)]
    pub vault: Account<'info, VaultState>,
    pub authority: Signer<'info>,
}

#[error_code]
pub enum VaultError {
    #[msg("Vault is locked and refuses withdrawals")]
    VaultLocked,
    #[msg("Signer does not match vault authority")]
    Unauthorized,
    #[msg("Withdrawal exceeds vault balance")]
    InsufficientFunds,
    #[msg("Vault balance overflow")]
    BalanceOverflow,
}

impl From<logic::VaultError> for VaultError {
    fn from(e: logic::VaultError) -> Self {
        match e {
            logic::VaultError::VaultLocked => VaultError::VaultLocked,
            logic::VaultError::Unauthorized => VaultError::Unauthorized,
            logic::VaultError::InsufficientFunds => VaultError::InsufficientFunds,
            logic::VaultError::BalanceOverflow => VaultError::BalanceOverflow,
        }
    }
}

fn core_err(e: logic::VaultError) -> Error {
    VaultError::from(e).into()
}

fn to_core(v: &VaultState) -> logic::Vault {
    logic::Vault { authority: v.authority.to_bytes(), balance: v.balance, locked: v.locked }
}

fn store(v: &mut VaultState, next: logic::Vault) {
    v.balance = next.balance;
    v.locked = next.locked;
}

pub fn init_vault(v: &mut VaultState, authority: Pubkey) {
    v.authority = authority;
    v.balance = 0;
    v.locked = false;
}

pub fn apply_deposit(v: &mut VaultState, amount: u64) -> Result<()> {
    store(v, logic::deposit(to_core(v), amount).map_err(core_err)?);
    Ok(())
}

/// Returns the lamports to pay out.
pub fn apply_withdraw(v: &mut VaultState, signer: Pubkey, amount: u64) -> Result<u64> {
    let out = logic::withdraw(to_core(v), signer.to_bytes(), amount).map_err(core_err)?;
    store(v, out.vault);
    Ok(out.paid)
}

pub fn apply_lock(v: &mut VaultState, signer: Pubkey) -> Result<()> {
    store(v, logic::lock(to_core(v), signer.to_bytes()).map_err(core_err)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vault(authority: Pubkey, balance: u64, locked: bool) -> VaultState {
        VaultState { authority, balance, locked }
    }

    fn is(e: Error, want: VaultError) -> bool {
        e == Error::from(want)
    }

    #[test]
    fn init_sets_authority_and_zero_state() {
        let auth = Pubkey::new_unique();
        let mut v = vault(Pubkey::default(), 9, true);
        init_vault(&mut v, auth);
        assert_eq!(to_core(&v), logic::Vault { authority: auth.to_bytes(), balance: 0, locked: false });
    }

    #[test]
    fn withdraw_passes_signer_and_amount_to_core() {
        let (auth, other) = (Pubkey::new_unique(), Pubkey::new_unique());
        let mut v = vault(auth, 10, false);
        assert_eq!(apply_withdraw(&mut v, auth, 4).unwrap(), 4);
        assert_eq!(v.balance, 6);
        // the same signer, a different party, gets the core's Unauthorized
        assert!(is(apply_withdraw(&mut v, other, 1).unwrap_err(), VaultError::Unauthorized));
        assert_eq!(v.balance, 6);
    }

    #[test]
    fn core_errors_map_and_state_is_unchanged() {
        let (auth, other) = (Pubkey::new_unique(), Pubkey::new_unique());
        let mut v = vault(auth, 10, true);
        let before = to_core(&v);
        assert!(is(apply_withdraw(&mut v, auth, 1).unwrap_err(), VaultError::VaultLocked));
        v.locked = false;
        let before_unlocked = to_core(&v);
        assert!(is(apply_withdraw(&mut v, other, 1).unwrap_err(), VaultError::Unauthorized));
        assert!(is(apply_withdraw(&mut v, auth, 11).unwrap_err(), VaultError::InsufficientFunds));
        assert_eq!(to_core(&v), before_unlocked);
        assert_ne!(before, before_unlocked);

        let mut full = vault(auth, u64::MAX, false);
        assert!(is(apply_deposit(&mut full, 1).unwrap_err(), VaultError::BalanceOverflow));
        assert_eq!(full.balance, u64::MAX);
        assert!(is(apply_lock(&mut full, other).unwrap_err(), VaultError::Unauthorized));
        assert!(!full.locked);
    }

    #[test]
    fn deposit_and_lock_write_back() {
        let auth = Pubkey::new_unique();
        let mut v = vault(auth, 1, false);
        apply_deposit(&mut v, 2).unwrap();
        assert_eq!(v.balance, 3);
        apply_lock(&mut v, auth).unwrap();
        assert!(v.locked);
        assert!(is(apply_withdraw(&mut v, auth, 1).unwrap_err(), VaultError::VaultLocked));
    }

    /// Hand-built `AccountInfo`s through the derived `Withdraw::try_accounts` (owner, discriminator,
    /// `mut` and `Signer` checks), then the same `apply_withdraw` the handler calls with the signer key.
    fn withdraw_via_accounts(stored: Pubkey, signer: Pubkey, signs: bool, amount: u64) -> Result<u64> {
        use std::collections::BTreeSet;
        let mut data = Vec::new();
        vault(stored, 10, false).try_serialize(&mut data).unwrap();
        let (vault_key, program_id, system) = (Pubkey::new_unique(), crate::ID, Pubkey::default());
        let (mut l1, mut l2) = (1_000_000u64, 1_000_000u64);
        let mut empty: Vec<u8> = Vec::new();
        let infos = [
            AccountInfo::new(&vault_key, false, true, &mut l1, &mut data, &program_id, false, 0),
            AccountInfo::new(&signer, signs, true, &mut l2, &mut empty, &system, false, 0),
        ];
        let mut slice: &[AccountInfo] = &infos;
        let (mut bumps, mut reallocs) = (WithdrawBumps::default(), BTreeSet::new());
        let mut accts = Withdraw::try_accounts(&program_id, &mut slice, &[], &mut bumps, &mut reallocs)?;
        let key = accts.signer.key();
        apply_withdraw(&mut accts.vault, key, amount)
    }

    #[test]
    fn withdraw_accounts_flow() {
        let auth = Pubkey::new_unique();
        assert_eq!(withdraw_via_accounts(auth, auth, true, 4).unwrap(), 4);
        let not_signer: Error = ErrorCode::AccountNotSigner.into();
        assert_eq!(withdraw_via_accounts(auth, auth, false, 4).unwrap_err(), not_signer);
        let other = Pubkey::new_unique();
        assert!(is(withdraw_via_accounts(auth, other, true, 4).unwrap_err(), VaultError::Unauthorized));
        assert!(is(withdraw_via_accounts(auth, auth, true, 11).unwrap_err(), VaultError::InsufficientFunds));
    }
}
