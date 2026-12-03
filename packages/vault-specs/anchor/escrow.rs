use anchor_lang::prelude::*;

declare_id!("Escro11111111111111111111111111111111111111");

/// Reference Anchor program corresponding to `VaultSpecs/Escrow.lean`.
/// Enforces single-use atomic swap settlement and maker-only cancellation refunds.
#[program]
pub mod escrow {
    use super::*;

    /// Atomically settle the swap when signed by the designated taker.
    // @lean-theorem VaultSpecs.Escrow.no_double_settle
    // @lean-theorem VaultSpecs.Escrow.no_settle_after_cancel
    // @lean-theorem VaultSpecs.Escrow.settle_conserves_value
    // @lean-theorem VaultSpecs.Escrow.no_cancel_after_settle
    pub fn settle(ctx: Context<SettleEscrow>) -> Result<()> {
        let escrow = &mut ctx.accounts.escrow;

        // @lean-theorem VaultSpecs.Escrow.no_double_settle
        // Removing this guard triggers mutation `escrow_double_claim`.
        require!(!escrow.settled, EscrowError::AlreadySettled);

        // @lean-theorem VaultSpecs.Escrow.no_settle_after_cancel
        require!(!escrow.cancelled, EscrowError::AlreadyCancelled);

        // Only the designated taker may finalize the swap.
        require_keys_eq!(
            ctx.accounts.taker.key(),
            escrow.taker,
            EscrowError::UnauthorizedTaker
        );

        let to_maker = escrow.taker_deposit;
        let to_taker = escrow.maker_deposit;

        // @lean-theorem VaultSpecs.Escrow.settle_conserves_value
        escrow.maker_deposit = 0;
        escrow.taker_deposit = 0;
        escrow.settled = true;

        **escrow.to_account_info().try_borrow_mut_lamports()? -= to_maker + to_taker;
        **ctx.accounts.maker.to_account_info().try_borrow_mut_lamports()? += to_maker;
        **ctx.accounts.taker.to_account_info().try_borrow_mut_lamports()? += to_taker;
        Ok(())
    }

    /// Cancel an unsettled escrow and refund the maker deposit exclusively to the maker.
    // @lean-theorem VaultSpecs.Escrow.no_cancel_after_settle
    // @lean-theorem VaultSpecs.Escrow.cancel_refunds_maker_only
    // @lean-theorem VaultSpecs.Escrow.cancel_conserves_value
    // @lean-theorem VaultSpecs.Escrow.no_settle_after_cancel
    pub fn cancel(ctx: Context<CancelEscrow>) -> Result<()> {
        let escrow = &mut ctx.accounts.escrow;

        // @lean-theorem VaultSpecs.Escrow.no_cancel_after_settle
        require!(!escrow.settled, EscrowError::AlreadySettled);
        require!(!escrow.cancelled, EscrowError::AlreadyCancelled);

        // @lean-theorem VaultSpecs.Escrow.cancel_refunds_maker_only
        require_keys_eq!(
            ctx.accounts.maker.key(),
            escrow.maker,
            EscrowError::UnauthorizedMaker
        );

        let refund_to_maker = escrow.maker_deposit;

        // @lean-theorem VaultSpecs.Escrow.cancel_refunds_maker_only
        // @lean-theorem VaultSpecs.Escrow.cancel_conserves_value
        escrow.maker_deposit = 0;
        escrow.cancelled = true;

        **escrow.to_account_info().try_borrow_mut_lamports()? -= refund_to_maker;
        **ctx.accounts.maker.to_account_info().try_borrow_mut_lamports()? += refund_to_maker;
        Ok(())
    }
}

#[account]
pub struct EscrowState {
    pub maker: Pubkey,
    pub taker: Pubkey,
    pub maker_deposit: u64,
    pub taker_deposit: u64,
    pub settled: bool,
    pub cancelled: bool,
}

#[derive(Accounts)]
pub struct SettleEscrow<'info> {
    #[account(mut)]
    pub escrow: Account<'info, EscrowState>,
    /// CHECK: Verified against `escrow.maker` when transferring payout.
    #[account(mut, address = escrow.maker)]
    pub maker: UncheckedAccount<'info>,
    #[account(mut)]
    pub taker: Signer<'info>,
}

#[derive(Accounts)]
pub struct CancelEscrow<'info> {
    #[account(mut)]
    pub escrow: Account<'info, EscrowState>,
    #[account(mut)]
    pub maker: Signer<'info>,
}

#[error_code]
pub enum EscrowError {
    #[msg("Escrow has already been settled")]
    AlreadySettled,
    #[msg("Escrow has already been cancelled")]
    AlreadyCancelled,
    #[msg("Signer does not match escrow taker")]
    UnauthorizedTaker,
    #[msg("Signer does not match escrow maker")]
    UnauthorizedMaker,
}
