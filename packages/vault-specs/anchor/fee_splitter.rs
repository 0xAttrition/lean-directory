use anchor_lang::prelude::*;
use vault_specs_core::fee_splitter as logic;

declare_id!("Sp1it11111111111111111111111111111111111111");

/// Reference Anchor program corresponding to `VaultSpecs/FeeSplitter.lean`.
/// Enforces exact 10,000 bps sum and conserves integer-division dust in treasury. Every guard and
/// payout is computed by `vault_specs_core::fee_splitter`; handlers hold no arithmetic.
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
        apply_initialize(&mut ctx.accounts.splitter, treasury_bps, creator_bps)
    }

    /// Atomically split `splitter.pool` between treasury and creator.
    // @lean-theorem VaultSpecs.FeeSplitter.split_bps_sum_valid
    // @lean-theorem VaultSpecs.FeeSplitter.split_never_overpays
    // @lean-theorem VaultSpecs.FeeSplitter.split_conserves_lamports
    // @lean-theorem VaultSpecs.FeeSplitter.zero_pool_noop
    // @lean-theorem VaultSpecs.FeeSplitter.split_empties_pool
    // @lean-theorem VaultSpecs.FeeSplitter.split_multi_round_conserves_lamports
    pub fn split(ctx: Context<SplitFees>) -> Result<()> {
        // Mutation `bps_exceeds_10000` weakens the bps-sum guard to per-field <= 10_000 checks.
        // Mutation `leak_rounding_dust` drops the dust, permanently burning lamports.
        // Dropping the creator payout triggers mutation `fee_splitter_zero_share`.
        apply_split(&mut ctx.accounts.splitter)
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

impl From<logic::SplitterError> for SplitterError {
    fn from(e: logic::SplitterError) -> Self {
        match e {
            logic::SplitterError::InvalidBpsSum => SplitterError::InvalidBpsSum,
            logic::SplitterError::MathOverflow => SplitterError::MathOverflow,
        }
    }
}

fn core_err(e: logic::SplitterError) -> Error {
    SplitterError::from(e).into()
}

fn to_core(s: &SplitterState) -> logic::Splitter {
    logic::Splitter {
        treasury_bps: s.treasury_bps,
        creator_bps: s.creator_bps,
        pool: s.pool,
        treasury: s.treasury,
        creator: s.creator,
    }
}

fn store(s: &mut SplitterState, next: logic::Splitter) {
    s.treasury_bps = next.treasury_bps;
    s.creator_bps = next.creator_bps;
    s.pool = next.pool;
    s.treasury = next.treasury;
    s.creator = next.creator;
}

pub fn apply_initialize(s: &mut SplitterState, treasury_bps: u16, creator_bps: u16) -> Result<()> {
    store(s, logic::initialize(treasury_bps, creator_bps).map_err(core_err)?);
    Ok(())
}

pub fn apply_split(s: &mut SplitterState) -> Result<()> {
    store(s, logic::split(to_core(s)).map_err(core_err)?);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn state(t: u16, c: u16, pool: u64) -> SplitterState {
        SplitterState { treasury_bps: t, creator_bps: c, pool, treasury: 0, creator: 0 }
    }

    fn is(e: Error, want: SplitterError) -> bool {
        e == Error::from(want)
    }

    #[test]
    fn initialize_writes_weights_and_empty_balances() {
        let mut s = state(1, 2, 3);
        s.treasury = 4;
        s.creator = 5;
        apply_initialize(&mut s, 2_500, 7_500).unwrap();
        assert_eq!(to_core(&s), logic::Splitter { treasury_bps: 2_500, creator_bps: 7_500, pool: 0, treasury: 0, creator: 0 });
    }

    #[test]
    fn split_matches_core_and_sends_dust_to_treasury() {
        let mut s = state(3_333, 6_667, 1_000_003);
        let want = logic::split(to_core(&s)).unwrap();
        apply_split(&mut s).unwrap();
        assert_eq!(to_core(&s), want);
        assert_eq!(s.pool, 0);
        assert_eq!(s.treasury + s.creator, 1_000_003);
        assert_eq!(s.creator, 1_000_003 * 6_667 / 10_000);
    }

    #[test]
    fn core_errors_map_and_state_is_unchanged() {
        let mut s = state(1, 1, 5);
        s.treasury = 9;
        let before = to_core(&s);
        assert!(is(apply_initialize(&mut s, 6_000, 6_000).unwrap_err(), SplitterError::InvalidBpsSum));
        assert_eq!(to_core(&s), before);
        s.treasury_bps = 6_000;
        s.creator_bps = 6_000;
        let before = to_core(&s);
        assert!(is(apply_split(&mut s).unwrap_err(), SplitterError::InvalidBpsSum));
        assert_eq!(to_core(&s), before);

        let mut full = state(10_000, 0, 1);
        full.treasury = u64::MAX;
        let before = to_core(&full);
        assert!(is(apply_split(&mut full).unwrap_err(), SplitterError::MathOverflow));
        assert_eq!(to_core(&full), before);
    }

    /// Hand-built `AccountInfo` through the derived `SplitFees::try_accounts` (owner, discriminator,
    /// `mut`), then the same `apply_split` the handler calls.
    fn split_via_accounts(owner: Pubkey) -> Result<(u64, u64, u64)> {
        use std::collections::BTreeSet;
        let mut data = Vec::new();
        state(5_000, 5_000, 7).try_serialize(&mut data).unwrap();
        let (key, program_id) = (Pubkey::new_unique(), crate::ID);
        let mut lamports = 1_000_000u64;
        let infos = [AccountInfo::new(&key, false, true, &mut lamports, &mut data, &owner, false, 0)];
        let mut slice: &[AccountInfo] = &infos;
        let (mut bumps, mut reallocs) = (SplitFeesBumps::default(), BTreeSet::new());
        let mut accts = SplitFees::try_accounts(&program_id, &mut slice, &[], &mut bumps, &mut reallocs)?;
        apply_split(&mut accts.splitter)?;
        Ok((accts.splitter.pool, accts.splitter.treasury, accts.splitter.creator))
    }

    #[test]
    fn split_accounts_flow() {
        assert_eq!(split_via_accounts(crate::ID).unwrap(), (0, 4, 3));
        let wrong_owner: Error = ErrorCode::AccountOwnedByWrongProgram.into();
        assert_eq!(split_via_accounts(Pubkey::new_unique()).unwrap_err(), wrong_owner);
    }
}
