use anchor_lang::prelude::*;
use vault_specs_core::timelock_vault as logic;

declare_id!("TimeL11111111111111111111111111111111111111");

/// Reference Anchor program corresponding to `VaultSpecs/TimeLockVault.lean`.
/// Enforces linear vesting from the start slot, cliff unlock, vesting cap, beneficiary-only claims, and schedule immutability.
/// Every guard and the vesting curve live in `vault_specs_core::timelock_vault`; handlers only
/// read the clock and move lamports.
#[program]
pub mod timelock_vault {
    use super::*;

    /// Initialize a vesting schedule with `start_slot < end_slot` and `cliff_slot <= end_slot`.
    // @lean-theorem VaultSpecs.TimeLockVault.full_vest_at_end_slot
    pub fn initialize(
        ctx: Context<InitializeTimeLock>,
        beneficiary: Pubkey,
        total_allocation: u64,
        start_slot: u64,
        cliff_slot: u64,
        end_slot: u64,
    ) -> Result<()> {
        let authority = ctx.accounts.authority.key();
        apply_initialize(
            &mut ctx.accounts.vault,
            beneficiary,
            authority,
            total_allocation,
            start_slot,
            cliff_slot,
            end_slot,
        )
    }

    /// Beneficiary-gated claim of accrued vested tokens at the current cluster slot.
    // @lean-theorem VaultSpecs.TimeLockVault.no_claim_before_cliff
    // @lean-theorem VaultSpecs.TimeLockVault.vested_bounded_by_total
    // @lean-theorem VaultSpecs.TimeLockVault.claim_requires_beneficiary
    // @lean-theorem VaultSpecs.TimeLockVault.claimed_never_exceeds_vested
    // @lean-theorem VaultSpecs.TimeLockVault.claim_preserves_schedule
    pub fn claim(ctx: Context<ClaimVested>, amount: u64) -> Result<()> {
        let current_slot = Clock::get()?.slot;
        let signer = ctx.accounts.beneficiary.key();

        // @lean-theorem VaultSpecs.TimeLockVault.no_claim_before_cliff
        // Removing the cliff guard triggers mutation `early_cliff_drain`.
        // @lean-theorem VaultSpecs.TimeLockVault.claim_requires_beneficiary
        // @lean-theorem VaultSpecs.TimeLockVault.vested_bounded_by_total
        // @lean-theorem VaultSpecs.TimeLockVault.full_vest_at_end_slot
        // @lean-theorem VaultSpecs.TimeLockVault.nothing_vests_before_start
        // @lean-theorem VaultSpecs.TimeLockVault.vested_never_ahead_of_schedule
        // Vesting from slot 0 instead of start_slot triggers mutation `timelock_vest_from_zero`.
        // @lean-theorem VaultSpecs.TimeLockVault.claimed_never_exceeds_vested
        // @lean-theorem VaultSpecs.TimeLockVault.claim_preserves_schedule
        let paid = apply_claim(&mut ctx.accounts.vault, signer, current_slot, amount)?;

        let from = ctx.accounts.vault.to_account_info();
        let to = ctx.accounts.beneficiary.to_account_info();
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
}

#[account]
pub struct TimeLockState {
    pub beneficiary: Pubkey,
    pub authority: Pubkey,
    pub total_allocation: u64,
    pub claimed: u64,
    pub start_slot: u64,
    pub cliff_slot: u64,
    pub end_slot: u64,
}

#[derive(Accounts)]
pub struct InitializeTimeLock<'info> {
    #[account(init, payer = authority, space = 8 + 32 + 32 + 8 + 8 + 8 + 8 + 8)]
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
    #[msg("Vesting needs start slot < end slot and cliff slot <= end slot")]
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

impl From<logic::TimeLockError> for TimeLockError {
    fn from(e: logic::TimeLockError) -> Self {
        match e {
            logic::TimeLockError::InvalidSchedule => TimeLockError::InvalidSchedule,
            logic::TimeLockError::CliffNotReached => TimeLockError::CliffNotReached,
            logic::TimeLockError::UnauthorizedBeneficiary => TimeLockError::UnauthorizedBeneficiary,
            logic::TimeLockError::ExceedsVested => TimeLockError::ExceedsVested,
            logic::TimeLockError::MathOverflow => TimeLockError::MathOverflow,
        }
    }
}

fn core_err(e: logic::TimeLockError) -> Error {
    TimeLockError::from(e).into()
}

fn to_core(v: &TimeLockState) -> logic::TimeLock {
    logic::TimeLock {
        beneficiary: v.beneficiary.to_bytes(),
        authority: v.authority.to_bytes(),
        total_allocation: v.total_allocation,
        claimed: v.claimed,
        start_slot: v.start_slot,
        cliff_slot: v.cliff_slot,
        end_slot: v.end_slot,
    }
}

fn store(v: &mut TimeLockState, next: logic::TimeLock) {
    v.beneficiary = Pubkey::new_from_array(next.beneficiary);
    v.authority = Pubkey::new_from_array(next.authority);
    v.total_allocation = next.total_allocation;
    v.claimed = next.claimed;
    v.start_slot = next.start_slot;
    v.cliff_slot = next.cliff_slot;
    v.end_slot = next.end_slot;
}

pub fn apply_initialize(
    v: &mut TimeLockState,
    beneficiary: Pubkey,
    authority: Pubkey,
    total_allocation: u64,
    start_slot: u64,
    cliff_slot: u64,
    end_slot: u64,
) -> Result<()> {
    let next = logic::initialize(
        beneficiary.to_bytes(),
        authority.to_bytes(),
        total_allocation,
        start_slot,
        cliff_slot,
        end_slot,
    )
    .map_err(core_err)?;
    store(v, next);
    Ok(())
}

/// Returns the lamports to pay out.
pub fn apply_claim(v: &mut TimeLockState, signer: Pubkey, current_slot: u64, amount: u64) -> Result<u64> {
    let out = logic::claim(to_core(v), signer.to_bytes(), current_slot, amount).map_err(core_err)?;
    store(v, out.vault);
    Ok(out.paid)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn lock(ben: Pubkey, auth: Pubkey) -> TimeLockState {
        let mut v = TimeLockState {
            beneficiary: Pubkey::default(),
            authority: Pubkey::default(),
            total_allocation: 0,
            claimed: 7,
            start_slot: 0,
            cliff_slot: 0,
            end_slot: 0,
        };
        apply_initialize(&mut v, ben, auth, 1_000, 100, 200, 1_100).unwrap();
        v
    }

    fn is(e: Error, want: TimeLockError) -> bool {
        e == Error::from(want)
    }

    #[test]
    fn initialize_writes_schedule_with_nothing_claimed() {
        let (b, a) = (Pubkey::new_unique(), Pubkey::new_unique());
        let v = lock(b, a);
        assert_eq!(
            to_core(&v),
            logic::TimeLock { beneficiary: b.to_bytes(), authority: a.to_bytes(), total_allocation: 1_000, claimed: 0, start_slot: 100, cliff_slot: 200, end_slot: 1_100 }
        );
    }

    #[test]
    fn claim_uses_the_slot_signer_and_amount_it_is_given() {
        let (b, a) = (Pubkey::new_unique(), Pubkey::new_unique());
        let mut v = lock(b, a);
        // linear from start slot 100: 500 of 1000 vested at slot 600, 100 at the cliff (slot 200)
        assert!(is(apply_claim(&mut v, b, 200, 101).unwrap_err(), TimeLockError::ExceedsVested));
        assert_eq!(apply_claim(&mut v, b, 600, 200).unwrap(), 200);
        assert_eq!(v.claimed, 200);
        assert!(is(apply_claim(&mut v, b, 600, 301).unwrap_err(), TimeLockError::ExceedsVested));
        assert_eq!(apply_claim(&mut v, b, 600, 300).unwrap(), 300);
        // a later slot unlocks more; schedule fields never change
        assert_eq!(apply_claim(&mut v, b, 5_000, 500).unwrap(), 500);
        assert_eq!((v.total_allocation, v.start_slot, v.cliff_slot, v.end_slot), (1_000, 100, 200, 1_100));
    }

    #[test]
    fn core_errors_map_and_state_is_unchanged() {
        let (b, a) = (Pubkey::new_unique(), Pubkey::new_unique());
        let mut v = lock(b, a);
        let before = to_core(&v);
        assert!(is(apply_initialize(&mut v, b, a, 1, 0, 5, 4).unwrap_err(), TimeLockError::InvalidSchedule));
        assert!(is(apply_initialize(&mut v, b, a, 1, 4, 0, 4).unwrap_err(), TimeLockError::InvalidSchedule));
        assert!(is(apply_claim(&mut v, b, 199, 0).unwrap_err(), TimeLockError::CliffNotReached));
        assert!(is(apply_claim(&mut v, a, 600, 1).unwrap_err(), TimeLockError::UnauthorizedBeneficiary));
        assert!(is(apply_claim(&mut v, b, 600, 501).unwrap_err(), TimeLockError::ExceedsVested));
        v.claimed = u64::MAX;
        let full = to_core(&v);
        assert!(is(apply_claim(&mut v, b, 600, 1).unwrap_err(), TimeLockError::MathOverflow));
        assert_eq!(to_core(&v), full);
        assert_ne!(before, full);
        v.claimed = 0;
        assert_eq!(to_core(&v), before);
    }

    /// Hand-built `AccountInfo`s through the derived `ClaimVested::try_accounts` (owner,
    /// discriminator, `mut`, `Signer`), then `apply_claim` with the beneficiary key and slot the
    /// handler passes.
    fn claim_via_accounts(signer: Pubkey, signs: bool, slot: u64, amount: u64) -> Result<u64> {
        use std::collections::BTreeSet;
        let ben = Pubkey::new_from_array([3; 32]);
        let mut data = Vec::new();
        lock(ben, Pubkey::new_unique()).try_serialize(&mut data).unwrap();
        let (vault_key, program_id, system) = (Pubkey::new_unique(), crate::ID, Pubkey::default());
        let (mut l1, mut l2) = (1_000_000u64, 1u64);
        let mut empty: Vec<u8> = Vec::new();
        let infos = [
            AccountInfo::new(&vault_key, false, true, &mut l1, &mut data, &program_id, false, 0),
            AccountInfo::new(&signer, signs, true, &mut l2, &mut empty, &system, false, 0),
        ];
        let mut slice: &[AccountInfo] = &infos;
        let (mut bumps, mut reallocs) = (ClaimVestedBumps::default(), BTreeSet::new());
        let mut accts = ClaimVested::try_accounts(&program_id, &mut slice, &[], &mut bumps, &mut reallocs)?;
        let key = accts.beneficiary.key();
        apply_claim(&mut accts.vault, key, slot, amount)
    }

    #[test]
    fn claim_accounts_flow() {
        let ben = Pubkey::new_from_array([3; 32]);
        assert_eq!(claim_via_accounts(ben, true, 600, 200).unwrap(), 200);
        let not_signer: Error = ErrorCode::AccountNotSigner.into();
        assert_eq!(claim_via_accounts(ben, false, 600, 200).unwrap_err(), not_signer);
        assert!(is(claim_via_accounts(Pubkey::new_unique(), true, 600, 1).unwrap_err(), TimeLockError::UnauthorizedBeneficiary));
        assert!(is(claim_via_accounts(ben, true, 199, 0).unwrap_err(), TimeLockError::CliffNotReached));
    }
}
