use anchor_lang::prelude::*;
use anchor_lang::system_program::{self, Transfer};

declare_id!("Vault11111111111111111111111111111111111111");

/// Reference Anchor program corresponding to `VaultSpecs/TokenVault.lean` and `VaultSpecs/Traces.lean`.
/// Each `require!` guard and state update maps directly to a Lean 4 theorem.
// @lean-theorem VaultSpecs.Traces.vault_trace_preserves_authority
// @lean-theorem VaultSpecs.Traces.vault_trace_conserves_solvency
// @lean-theorem VaultSpecs.Traces.vault_trace_lock_is_permanent
// @lean-theorem VaultSpecs.Traces.vault_trace_total_withdrawn_le_deposited
#[program]
pub mod token_vault {
    use super::*;

    /// Initialize a vault PDA controlled by `authority`.
    pub fn initialize(ctx: Context<Initialize>) -> Result<()> {
        let vault = &mut ctx.accounts.vault;
        vault.authority = ctx.accounts.authority.key();
        vault.balance = 0;
        vault.locked = false;
        Ok(())
    }

    /// Permissionless deposit into the vault.
    // @lean-theorem VaultSpecs.TokenVault.deposit_preserves_authority
    // @lean-theorem VaultSpecs.TokenVault.deposit_then_withdraw_roundtrip
    pub fn deposit(ctx: Context<Deposit>, amount: u64) -> Result<()> {
        let cpi_ctx = CpiContext::new(
            ctx.accounts.system_program.to_account_info(),
            Transfer {
                from: ctx.accounts.depositor.to_account_info(),
                to: ctx.accounts.vault.to_account_info(),
            },
        );
        system_program::transfer(cpi_ctx, amount)?;

        let vault = &mut ctx.accounts.vault;
        // @lean-theorem VaultSpecs.TokenVault.deposit_preserves_authority
        vault.balance = vault
            .balance
            .checked_add(amount)
            .ok_or(VaultError::BalanceOverflow)?;
        Ok(())
    }

    /// Authority-gated withdrawal from the vault.
    // @lean-theorem VaultSpecs.TokenVault.locked_vault_blocks_withdraw
    // @lean-theorem VaultSpecs.TokenVault.withdraw_requires_authority
    // @lean-theorem VaultSpecs.TokenVault.withdraw_never_overdraws
    // @lean-theorem VaultSpecs.TokenVault.withdraw_conserves_total
    pub fn withdraw(ctx: Context<Withdraw>, amount: u64) -> Result<()> {
        let vault = &mut ctx.accounts.vault;

        // @lean-theorem VaultSpecs.TokenVault.locked_vault_blocks_withdraw
        require!(!vault.locked, VaultError::VaultLocked);

        // @lean-theorem VaultSpecs.TokenVault.withdraw_requires_authority
        // Removing this guard triggers mutation `skip_signer_check`.
        require_keys_eq!(
            ctx.accounts.signer.key(),
            vault.authority,
            VaultError::Unauthorized
        );

        // @lean-theorem VaultSpecs.TokenVault.withdraw_never_overdraws
        // @lean-theorem VaultSpecs.TokenVault.withdraw_conserves_total
        require!(amount <= vault.balance, VaultError::InsufficientFunds);

        vault.balance = vault
            .balance
            .checked_sub(amount)
            .ok_or(VaultError::InsufficientFunds)?;

        **vault.to_account_info().try_borrow_mut_lamports()? -= amount;
        **ctx.accounts.signer.to_account_info().try_borrow_mut_lamports()? += amount;
        Ok(())
    }

    /// Emergency vault freeze callable only by `authority`.
    // @lean-theorem VaultSpecs.TokenVault.locked_vault_blocks_withdraw
    // @lean-theorem VaultSpecs.Traces.vault_trace_lock_is_permanent
    pub fn lock(ctx: Context<LockVault>) -> Result<()> {
        let vault = &mut ctx.accounts.vault;
        require_keys_eq!(
            ctx.accounts.authority.key(),
            vault.authority,
            VaultError::Unauthorized
        );
        vault.locked = true;
        Ok(())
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
