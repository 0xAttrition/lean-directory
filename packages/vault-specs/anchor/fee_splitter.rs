use anchor_lang::prelude::*;

declare_id!("Split11111111111111111111111111111111111111");

/// Basis-point denominator (100% = 10,000 bps).
pub const BPS_DENOM: u128 = 10_000;

/// Reference Anchor program corresponding to `VaultSpecs/FeeSplitter.lean`.
/// Enforces exact 10,000 bps sum and conserves integer-division dust in treasury.
#[program]
pub mod fee_splitter {
    use super::*;

    /// Configure splitter weights.
    // @lean-theorem VaultSpecs.FeeSplitter.split_bps_sum_valid
    pub fn initialize(
        ctx: Context<Initialize>,
        treasury_bps: u16,
        creator_bps: u16,
    ) -> Result<()> {
        // @lean-theorem VaultSpecs.FeeSplitter.split_bps_sum_valid
        // Checking each bps <= 10_000 separately triggers mutation `bps_exceeds_10000`.
        require!(
            (treasury_bps as u128) + (creator_bps as u128) == BPS_DENOM,
            SplitterError::InvalidBpsSum
        );

        let splitter = &mut ctx.accounts.splitter;
        splitter.treasury_bps = treasury_bps;
        splitter.creator_bps = creator_bps;
        splitter.pool = 0;
        splitter.treasury = 0;
        splitter.creator = 0;
        Ok(())
    }

    /// Atomically split `splitter.pool` between treasury and creator.
    // @lean-theorem VaultSpecs.FeeSplitter.split_bps_sum_valid
    // @lean-theorem VaultSpecs.FeeSplitter.split_never_overpays
    // @lean-theorem VaultSpecs.FeeSplitter.split_conserves_lamports
    // @lean-theorem VaultSpecs.FeeSplitter.zero_pool_noop
    // @lean-theorem VaultSpecs.FeeSplitter.split_empties_pool
    // @lean-theorem VaultSpecs.FeeSplitter.split_multi_round_conserves_lamports
    pub fn split(ctx: Context<SplitFees>) -> Result<()> {
        let splitter = &mut ctx.accounts.splitter;

        // @lean-theorem VaultSpecs.FeeSplitter.split_bps_sum_valid
        // Mutation `bps_exceeds_10000` weakens this to per-field <= 10_000 checks.
        require!(
            (splitter.treasury_bps as u128) + (splitter.creator_bps as u128) == BPS_DENOM,
            SplitterError::InvalidBpsSum
        );

        let pool = splitter.pool as u128;

        // @lean-theorem VaultSpecs.FeeSplitter.split_never_overpays
        let treasury_base = pool
            .checked_mul(splitter.treasury_bps as u128)
            .ok_or(SplitterError::MathOverflow)?
            / BPS_DENOM;
        let creator_share = pool
            .checked_mul(splitter.creator_bps as u128)
            .ok_or(SplitterError::MathOverflow)?
            / BPS_DENOM;

        // @lean-theorem VaultSpecs.FeeSplitter.split_conserves_lamports
        // Integer floor division can leave up to 1 lamport of remainder dust.
        // Mutation `leak_rounding_dust` drops `dust`, permanently burning lamports.
        let dust = pool
            .checked_sub(treasury_base + creator_share)
            .ok_or(SplitterError::MathOverflow)?;

        let treasury_payout = (treasury_base + dust) as u64;
        let creator_payout = creator_share as u64;

        // @lean-theorem VaultSpecs.FeeSplitter.split_empties_pool
        // @lean-theorem VaultSpecs.FeeSplitter.zero_pool_noop
        // @lean-theorem VaultSpecs.FeeSplitter.split_multi_round_conserves_lamports
        // Dropping `creator_payout` triggers mutation `fee_splitter_zero_share`.
        splitter.pool = 0;
        splitter.treasury = splitter
            .treasury
            .checked_add(treasury_payout)
            .ok_or(SplitterError::MathOverflow)?;
        splitter.creator = splitter
            .creator
            .checked_add(creator_payout)
            .ok_or(SplitterError::MathOverflow)?;

        Ok(())
    }
}

#[account]
pub struct SplitterState {
    pub treasury_bps: u16,
    pub creator_bps: u16,
    pub pool: u64,
    pub treasury: u64,
    pub creator: u64,
}

#[derive(Accounts)]
pub struct Initialize<'info> {
    #[account(init, payer = payer, space = 8 + 2 + 2 + 8 + 8 + 8)]
    pub splitter: Account<'info, SplitterState>,
    #[account(mut)]
    pub payer: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct SplitFees<'info> {
    #[account(mut)]
    pub splitter: Account<'info, SplitterState>,
}

#[error_code]
pub enum SplitterError {
    #[msg("Basis points must sum to exactly 10,000")]
    InvalidBpsSum,
    #[msg("Checked arithmetic overflow")]
    MathOverflow,
}
