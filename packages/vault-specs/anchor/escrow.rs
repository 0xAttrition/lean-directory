use anchor_lang::prelude::*;
use anchor_lang::system_program;
use vault_specs_core::escrow as logic;

declare_id!("Escro11111111111111111111111111111111111111");

/// Reference Anchor program corresponding to `VaultSpecs/Escrow.lean`.
/// The taker settles by paying exactly the agreed amount in the same instruction; settlement is single-use
/// and exclusive with cancellation, and a maker cancel refunds both sides. Every guard and state change is
/// computed by `vault_specs_core::escrow`; handlers only move lamports.
#[program]
pub mod escrow {
    use super::*;

    /// Atomically settle the swap: the designated taker pays `payment` into the escrow, which must make
    /// the taker side exactly `taker_amount`; the maker gets `taker_amount`, the taker the maker deposit.
    // @lean-theorem VaultSpecs.Escrow.settle_requires_agreed_payment
    // @lean-theorem VaultSpecs.Escrow.no_double_settle
    // @lean-theorem VaultSpecs.Escrow.no_settle_after_cancel
    // @lean-theorem VaultSpecs.Escrow.settle_conserves_value
    // @lean-theorem VaultSpecs.Escrow.no_cancel_after_settle
    pub fn settle(ctx: Context<SettleEscrow>, payment: u64) -> Result<()> {
        // @lean-theorem VaultSpecs.Escrow.no_double_settle
        // Removing this guard triggers mutation `escrow_double_claim`.
        // @lean-theorem VaultSpecs.Escrow.no_settle_after_cancel
        // Only the designated taker may finalize the swap.
        // @lean-theorem VaultSpecs.Escrow.settle_requires_agreed_payment
        // Dropping the payment check triggers mutation `escrow_short_payment`.
        // @lean-theorem VaultSpecs.Escrow.settle_conserves_value
        let taker = ctx.accounts.taker.key();
        let (to_maker, to_taker) = apply_settle(&mut ctx.accounts.escrow, taker, payment)?;

        let escrow = ctx.accounts.escrow.to_account_info();
        system_program::transfer(
            CpiContext::new(
                ctx.accounts.system_program.to_account_info(),
                system_program::Transfer { from: ctx.accounts.taker.to_account_info(), to: escrow.clone() },
            ),
            payment,
        )?;
        pay(&escrow, &ctx.accounts.maker.to_account_info(), to_maker)?;
        pay(&escrow, &ctx.accounts.taker.to_account_info(), to_taker)
    }

    /// Cancel an unsettled escrow: the maker deposit goes back to the maker and any taker deposit to the taker.
    // @lean-theorem VaultSpecs.Escrow.no_cancel_after_settle
    // @lean-theorem VaultSpecs.Escrow.cancel_refunds_both_parties
    // @lean-theorem VaultSpecs.Escrow.cancel_conserves_value
    // @lean-theorem VaultSpecs.Escrow.no_settle_after_cancel
    pub fn cancel(ctx: Context<CancelEscrow>) -> Result<()> {
        let maker = ctx.accounts.maker.key();
        let (to_maker, to_taker) = apply_cancel(&mut ctx.accounts.escrow, maker)?;

        let escrow = ctx.accounts.escrow.to_account_info();
        pay(&escrow, &ctx.accounts.maker.to_account_info(), to_maker)?;
        pay(&escrow, &ctx.accounts.taker.to_account_info(), to_taker)
    }
}

fn pay(from: &AccountInfo, to: &AccountInfo, lamports: u64) -> Result<()> {
    **from.try_borrow_mut_lamports()? =
        from.lamports().checked_sub(lamports).ok_or(ProgramError::ArithmeticOverflow)?;
    **to.try_borrow_mut_lamports()? =
        to.lamports().checked_add(lamports).ok_or(ProgramError::ArithmeticOverflow)?;
    Ok(())
}

#[account]
pub struct EscrowState {
    pub maker: Pubkey,
    pub taker: Pubkey,
    pub maker_deposit: u64,
    pub taker_amount: u64,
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
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct CancelEscrow<'info> {
    #[account(mut)]
    pub escrow: Account<'info, EscrowState>,
    #[account(mut)]
    pub maker: Signer<'info>,
    /// CHECK: Verified against `escrow.taker`; receives any taker deposit back.
    #[account(mut, address = escrow.taker)]
    pub taker: UncheckedAccount<'info>,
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
    #[msg("Taker deposit plus payment must equal the agreed taker amount")]
    WrongPayment,
}

impl From<logic::EscrowError> for EscrowError {
    fn from(e: logic::EscrowError) -> Self {
        match e {
            logic::EscrowError::AlreadySettled => EscrowError::AlreadySettled,
            logic::EscrowError::AlreadyCancelled => EscrowError::AlreadyCancelled,
            logic::EscrowError::UnauthorizedTaker => EscrowError::UnauthorizedTaker,
            logic::EscrowError::UnauthorizedMaker => EscrowError::UnauthorizedMaker,
            logic::EscrowError::WrongPayment => EscrowError::WrongPayment,
        }
    }
}

fn core_err(e: logic::EscrowError) -> Error {
    EscrowError::from(e).into()
}

fn to_core(e: &EscrowState) -> logic::Escrow {
    logic::Escrow {
        maker: e.maker.to_bytes(),
        taker: e.taker.to_bytes(),
        maker_deposit: e.maker_deposit,
        taker_amount: e.taker_amount,
        taker_deposit: e.taker_deposit,
        settled: e.settled,
        cancelled: e.cancelled,
    }
}

fn store(e: &mut EscrowState, next: logic::Escrow) {
    e.maker_deposit = next.maker_deposit;
    e.taker_deposit = next.taker_deposit;
    e.settled = next.settled;
    e.cancelled = next.cancelled;
}

/// Returns `(to_maker, to_taker)` lamports.
pub fn apply_settle(e: &mut EscrowState, signer: Pubkey, payment: u64) -> Result<(u64, u64)> {
    let out = logic::settle(to_core(e), signer.to_bytes(), payment).map_err(core_err)?;
    store(e, out.escrow);
    Ok((out.to_maker, out.to_taker))
}

/// Returns `(refund_to_maker, refund_to_taker)` lamports.
pub fn apply_cancel(e: &mut EscrowState, signer: Pubkey) -> Result<(u64, u64)> {
    let out = logic::cancel(to_core(e), signer.to_bytes()).map_err(core_err)?;
    store(e, out.escrow);
    Ok((out.refund_to_maker, out.refund_to_taker))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn escrow(maker: Pubkey, taker: Pubkey) -> EscrowState {
        EscrowState { maker, taker, maker_deposit: 5, taker_amount: 8, taker_deposit: 3, settled: false, cancelled: false }
    }

    fn is(e: Error, want: EscrowError) -> bool {
        e == Error::from(want)
    }

    #[test]
    fn settle_needs_the_taker_and_the_agreed_payment() {
        let (m, t) = (Pubkey::new_unique(), Pubkey::new_unique());
        let mut e = escrow(m, t);
        let before = to_core(&e);
        assert!(is(apply_settle(&mut e, m, 5).unwrap_err(), EscrowError::UnauthorizedTaker));
        // 3 already deposited + 5 = the agreed 8; a short (or long, or zero) payment is rejected
        assert!(is(apply_settle(&mut e, t, 0).unwrap_err(), EscrowError::WrongPayment));
        assert!(is(apply_settle(&mut e, t, 4).unwrap_err(), EscrowError::WrongPayment));
        assert!(is(apply_settle(&mut e, t, 6).unwrap_err(), EscrowError::WrongPayment));
        assert_eq!(to_core(&e), before);
        assert_eq!(apply_settle(&mut e, t, 5).unwrap(), (8, 5));
        assert_eq!((e.maker_deposit, e.taker_deposit, e.settled), (0, 0, true));
    }

    #[test]
    fn cancel_refunds_both_parties_and_leaves_nothing_locked() {
        let (m, t) = (Pubkey::new_unique(), Pubkey::new_unique());
        let mut e = escrow(m, t);
        let before = to_core(&e);
        assert!(is(apply_cancel(&mut e, t).unwrap_err(), EscrowError::UnauthorizedMaker));
        assert_eq!(to_core(&e), before);
        assert_eq!(apply_cancel(&mut e, m).unwrap(), (5, 3));
        assert_eq!((e.maker_deposit, e.taker_deposit, e.cancelled), (0, 0, true));
    }

    #[test]
    fn terminal_states_map_and_state_is_unchanged() {
        let (m, t) = (Pubkey::new_unique(), Pubkey::new_unique());
        let mut e = escrow(m, t);
        apply_settle(&mut e, t, 5).unwrap();
        let settled = to_core(&e);
        assert!(is(apply_settle(&mut e, t, 8).unwrap_err(), EscrowError::AlreadySettled));
        assert!(is(apply_cancel(&mut e, m).unwrap_err(), EscrowError::AlreadySettled));
        assert_eq!(to_core(&e), settled);

        let mut c = escrow(m, t);
        apply_cancel(&mut c, m).unwrap();
        let cancelled = to_core(&c);
        assert!(is(apply_settle(&mut c, t, 5).unwrap_err(), EscrowError::AlreadyCancelled));
        assert!(is(apply_cancel(&mut c, m).unwrap_err(), EscrowError::AlreadyCancelled));
        assert_eq!(to_core(&c), cancelled);
    }

    /// Hand-built `AccountInfo`s through the derived `SettleEscrow::try_accounts` (owner,
    /// discriminator, `address = escrow.maker`, `Signer` and System Program checks), then `apply_settle`
    /// with the taker key and payment the handler passes.
    fn settle_via_accounts(maker_key: Pubkey, taker_signs: bool) -> Result<(u64, u64)> {
        use std::collections::BTreeSet;
        let (m, t) = (Pubkey::new_unique(), Pubkey::new_unique());
        let mut data = Vec::new();
        escrow(m, t).try_serialize(&mut data).unwrap();
        let (escrow_key, program_id, system) = (Pubkey::new_unique(), crate::ID, Pubkey::default());
        let (mut l1, mut l2, mut l3, mut l4) = (1_000_000u64, 1u64, 1u64, 1u64);
        let (mut e1, mut e2, mut e3): (Vec<u8>, Vec<u8>, Vec<u8>) = (Vec::new(), Vec::new(), Vec::new());
        let sys_id = anchor_lang::system_program::ID;
        let maker_key = if maker_key == Pubkey::default() { m } else { maker_key };
        let infos = [
            AccountInfo::new(&escrow_key, false, true, &mut l1, &mut data, &program_id, false, 0),
            AccountInfo::new(&maker_key, false, true, &mut l2, &mut e1, &system, false, 0),
            AccountInfo::new(&t, taker_signs, true, &mut l3, &mut e2, &system, false, 0),
            AccountInfo::new(&sys_id, false, false, &mut l4, &mut e3, &system, true, 0),
        ];
        let mut slice: &[AccountInfo] = &infos;
        let (mut bumps, mut reallocs) = (SettleEscrowBumps::default(), BTreeSet::new());
        let mut accts = SettleEscrow::try_accounts(&program_id, &mut slice, &[], &mut bumps, &mut reallocs)?;
        let key = accts.taker.key();
        apply_settle(&mut accts.escrow, key, 5)
    }

    #[test]
    fn settle_accounts_flow() {
        assert_eq!(settle_via_accounts(Pubkey::default(), true).unwrap(), (8, 5));
        let not_signer: Error = ErrorCode::AccountNotSigner.into();
        assert_eq!(settle_via_accounts(Pubkey::default(), false).unwrap_err(), not_signer);
        let wrong_address: Error = ErrorCode::ConstraintAddress.into();
        assert_eq!(settle_via_accounts(Pubkey::new_unique(), true).unwrap_err(), wrong_address);
    }
}
