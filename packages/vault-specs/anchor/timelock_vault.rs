use anchor_lang::prelude::*;

declare_id!("TimeL11111111111111111111111111111111111111");

/// Reference Anchor program corresponding to `VaultSpecs/TimeLockVault.lean`.
/// Enforces cliff unlock, linear vesting cap, beneficiary-only claims, and schedule immutability.
#[program]
pub mod timelock_vault {
    use super::*;

    /// Initialize a vesting schedule with `cliff_slot <= end_slot`.
    // @lean-theorem VaultSpecs.TimeLockVault.full_vest_at_end_slot
    pub fn initialize(
        ctx: Context<InitializeTimeLock>,
        beneficiary: Pubkey,
        total_allocation: u64,
        cliff_slot: u64,
        end_slot: u64,
    ) -> Result<()> {
        require!(cliff_slot <= end_slot, TimeLockError::InvalidSchedule);

        let vault = &mut ctx.accounts.vault;
        vault.beneficiary = beneficiary;
        vault.authority = ctx.accounts.authority.key();
        vault.total_allocation = total_allocation;
        vault.claimed = 0;
        vault.cliff_slot = cliff_slot;
        vault.end_slot = end_slot;
        Ok(())
    }

    /// Beneficiary-gated claim of accrued vested tokens at the current cluster slot.
    // @lean-theorem VaultSpecs.TimeLockVault.no_claim_before_cliff
    // @lean-theorem VaultSpecs.TimeLockVault.vested_bounded_by_total
    // @lean-theorem VaultSpecs.TimeLockVault.claim_requires_beneficiary
    // @lean-theorem VaultSpecs.TimeLockVault.claimed_never_exceeds_vested
    // @lean-theorem VaultSpecs.TimeLockVault.claim_preserves_schedule
    pub fn claim(ctx: Context<ClaimVested>, amount: u64) -> Result<()> {
        let vault = &mut ctx.accounts.vault;
        let current_slot = Clock::get()?.slot;

        // @lean-theorem VaultSpecs.TimeLockVault.no_claim_before_cliff
        // Removing this guard triggers mutation `early_cliff_drain`.
        require!(current_slot >= vault.cliff_slot, TimeLockError::CliffNotReached);

        // @lean-theorem VaultSpecs.TimeLockVault.claim_requires_beneficiary
        require_keys_eq!(
            ctx.accounts.beneficiary.key(),
            vault.beneficiary,
            TimeLockError::UnauthorizedBeneficiary
        );

        // @lean-theorem VaultSpecs.TimeLockVault.vested_bounded_by_total
        // @lean-theorem VaultSpecs.TimeLockVault.full_vest_at_end_slot
        let vested = linear_vested(vault, current_slot)?;

        // @lean-theorem VaultSpecs.TimeLockVault.claimed_never_exceeds_vested
        let next_claimed = vault
            .claimed
            .checked_add(amount)
            .ok_or(TimeLockError::MathOverflow)?;
        require!(next_claimed <= vested, TimeLockError::ExceedsVested);

        // @lean-theorem VaultSpecs.TimeLockVault.claim_preserves_schedule
        vault.claimed = next_claimed;

        **vault.to_account_info().try_borrow_mut_lamports()? -= amount;
        **ctx
            .accounts
            .beneficiary
            .to_account_info()
            .try_borrow_mut_lamports()? += amount;
        Ok(())
    }
}

/// Linear vesting curve matching `VaultSpecs.TimeLockVault.linearVested`.
// @lean-theorem VaultSpecs.TimeLockVault.vested_bounded_by_total
pub fn linear_vested(vault: &TimeLockState, current_slot: u64) -> Result<u64> {
    if current_slot >= vault.end_slot {
        return Ok(vault.total_allocation);
    }
    let numerator = (vault.total_allocation as u128)
        .checked_mul(current_slot as u128)
        .ok_or(TimeLockError::MathOverflow)?;
    let vested = numerator / (vault.end_slot as u128);
    Ok(vested as u64)
}

#[account]
pub struct TimeLockState {
    pub beneficiary: Pubkey,
    pub authority: Pubkey,
    pub total_allocation: u64,
    pub claimed: u64,
    pub cliff_slot: u64,
    pub end_slot: u64,
}

#[derive(Accounts)]
pub struct InitializeTimeLock<'info> {
    #[account(init, payer = authority, space = 8 + 32 + 32 + 8 + 8 + 8 + 8)]
    pub vault: Account<'info, TimeLockState>,
    #[account(mut)]
    pub authority: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct ClaimVested<'info> {
    #[account(mut)]
    pub vault: Account<'info, TimeLockState>,
    #[account(mut)]
    pub beneficiary: Signer<'info>,
}

#[error_code]
pub enum TimeLockError {
    #[msg("Vesting cliff slot must not exceed end slot")]
    InvalidSchedule,
    #[msg("Tokens cannot be claimed before the cliff slot")]
    CliffNotReached,
    #[msg("Signer does not match vault beneficiary")]
    UnauthorizedBeneficiary,
    #[msg("Requested claim exceeds currently vested allocation")]
    ExceedsVested,
    #[msg("Checked arithmetic overflow")]
    MathOverflow,
}
