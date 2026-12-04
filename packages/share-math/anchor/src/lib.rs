//! Reference Anchor wrapper for `share-math-core`.
//!
//! Handlers hold no arithmetic of their own: every conversion and state change is computed by
//! `share_math_core`, which mirrors the ShareMath Lean definitions. Each handler adds a slippage bound
//! (`min_shares`, `max_assets`, `max_shares`, `min_assets`) chosen by the user, the defence the ShareMath
//! README names for the multi-victim rounding attack.
//!
//! Scope: share accounting only. Token transfer CPIs, per-user share balances and signer rules are left
//! to the integrating program and are not covered by any theorem.

use anchor_lang::prelude::*;
use share_math_core as sm;

declare_id!("FvmtyJeFRBjYdQLLLPjCs2VTFQ1pEQySF1UToRF26CyG");

#[program]
pub mod share_vault {
    use super::*;

    pub fn initialize(ctx: Context<Initialize>, v_assets: u64, v_shares: u64) -> Result<()> {
        let authority = ctx.accounts.authority.key();
        init_vault(&mut ctx.accounts.vault, authority, v_assets, v_shares)
    }

    // @lean-theorem ShareMath.zero_share_deposit_rejected
    // @lean-theorem ShareMath.deposit_share_price_nondecreasing
    pub fn deposit(ctx: Context<Operate>, assets: u64, min_shares: u64) -> Result<()> {
        apply_deposit(&mut ctx.accounts.vault, assets, min_shares).map(|_| ())
    }

    // @lean-theorem ShareMath.mint_share_price_nondecreasing
    pub fn mint(ctx: Context<Operate>, shares: u64, max_assets: u64) -> Result<()> {
        apply_mint(&mut ctx.accounts.vault, shares, max_assets).map(|_| ())
    }

    // @lean-theorem ShareMath.withdraw_share_price_nondecreasing
    pub fn withdraw(ctx: Context<Operate>, assets: u64, max_shares: u64) -> Result<()> {
        apply_withdraw(&mut ctx.accounts.vault, assets, max_shares).map(|_| ())
    }

    // @lean-theorem ShareMath.redeem_share_price_nondecreasing
    // @lean-theorem ShareMath.redeem_le_total_assets_reachable
    pub fn redeem(ctx: Context<Operate>, shares: u64, min_assets: u64) -> Result<()> {
        apply_redeem(&mut ctx.accounts.vault, shares, min_assets).map(|_| ())
    }
}

#[account]
#[derive(InitSpace, Debug, PartialEq, Eq)]
pub struct ShareVault {
    pub authority: Pubkey,
    pub total_assets: u64,
    pub total_shares: u64,
    pub v_assets: u64,
    pub v_shares: u64,
}

#[derive(Accounts)]
pub struct Initialize<'info> {
    #[account(init, payer = authority, space = 8 + ShareVault::INIT_SPACE)]
    pub vault: Account<'info, ShareVault>,
    #[account(mut)]
    pub authority: Signer<'info>,
    pub system_program: Program<'info, System>,
}

#[derive(Accounts)]
pub struct Operate<'info> {
    #[account(mut, has_one = authority)]
    pub vault: Account<'info, ShareVault>,
    pub authority: Signer<'info>,
}

#[error_code]
pub enum ShareVaultError {
    #[msg("virtual offsets must be positive")]
    InvalidOffsets,
    #[msg("arithmetic overflow")]
    MathOverflow,
    #[msg("deposit would mint zero shares")]
    ZeroShares,
    #[msg("not enough assets in the vault")]
    InsufficientAssets,
    #[msg("not enough shares outstanding")]
    InsufficientShares,
    #[msg("slippage bound exceeded")]
    Slippage,
}

impl From<sm::ShareMathError> for ShareVaultError {
    fn from(e: sm::ShareMathError) -> Self {
        match e {
            sm::ShareMathError::MathOverflow => ShareVaultError::MathOverflow,
            sm::ShareMathError::ZeroShares => ShareVaultError::ZeroShares,
            sm::ShareMathError::InsufficientAssets => ShareVaultError::InsufficientAssets,
            sm::ShareMathError::InsufficientShares => ShareVaultError::InsufficientShares,
        }
    }
}

fn to_core(v: &ShareVault) -> sm::Vault {
    sm::Vault {
        total_assets: v.total_assets,
        total_shares: v.total_shares,
        v_assets: v.v_assets,
        v_shares: v.v_shares,
    }
}

fn store(v: &mut ShareVault, next: sm::Vault) {
    v.total_assets = next.total_assets;
    v.total_shares = next.total_shares;
}

fn core_err(e: sm::ShareMathError) -> Error {
    ShareVaultError::from(e).into()
}

pub fn init_vault(v: &mut ShareVault, authority: Pubkey, v_assets: u64, v_shares: u64) -> Result<()> {
    require!(v_assets > 0 && v_shares > 0, ShareVaultError::InvalidOffsets);
    v.authority = authority;
    v.total_assets = 0;
    v.total_shares = 0;
    v.v_assets = v_assets;
    v.v_shares = v_shares;
    Ok(())
}

/// Returns shares minted. Fails if fewer than `min_shares` would be minted.
pub fn apply_deposit(v: &mut ShareVault, assets: u64, min_shares: u64) -> Result<u64> {
    let (next, shares) = sm::deposit(&to_core(v), assets).map_err(core_err)?;
    require!(shares >= min_shares, ShareVaultError::Slippage);
    store(v, next);
    Ok(shares)
}

/// Returns assets charged. Fails if more than `max_assets` would be charged.
pub fn apply_mint(v: &mut ShareVault, shares: u64, max_assets: u64) -> Result<u64> {
    let (next, assets) = sm::mint(&to_core(v), shares).map_err(core_err)?;
    require!(assets <= max_assets, ShareVaultError::Slippage);
    store(v, next);
    Ok(assets)
}

/// Returns shares burned. Fails if more than `max_shares` would be burned.
pub fn apply_withdraw(v: &mut ShareVault, assets: u64, max_shares: u64) -> Result<u64> {
    let (next, shares) = sm::withdraw(&to_core(v), assets).map_err(core_err)?;
    require!(shares <= max_shares, ShareVaultError::Slippage);
    store(v, next);
    Ok(shares)
}

/// Returns assets paid. Fails if fewer than `min_assets` would be paid.
pub fn apply_redeem(v: &mut ShareVault, shares: u64, min_assets: u64) -> Result<u64> {
    let (next, assets) = sm::redeem(&to_core(v), shares).map_err(core_err)?;
    require!(assets >= min_assets, ShareVaultError::Slippage);
    store(v, next);
    Ok(assets)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn vault(va: u64, vs: u64) -> ShareVault {
        let mut v = ShareVault { authority: Pubkey::default(), total_assets: 0, total_shares: 0, v_assets: 0, v_shares: 0 };
        init_vault(&mut v, Pubkey::default(), va, vs).unwrap();
        v
    }

    fn is(e: Error, want: ShareVaultError) -> bool {
        e == Error::from(want)
    }

    #[test]
    fn rejects_zero_offsets() {
        let mut v = vault(1, 1);
        assert!(is(init_vault(&mut v, Pubkey::default(), 0, 1).unwrap_err(), ShareVaultError::InvalidOffsets));
        assert!(is(init_vault(&mut v, Pubkey::default(), 1, 0).unwrap_err(), ShareVaultError::InvalidOffsets));
    }

    #[test]
    fn astra_victims_rejected_and_state_unchanged() {
        let mut v = vault(1, 1);
        assert_eq!(apply_deposit(&mut v, 1, 0).unwrap(), 1);
        v.total_assets += 3; // donation
        let before = v.clone();
        for _ in 0..6 {
            assert!(is(apply_deposit(&mut v, 1, 0).unwrap_err(), ShareVaultError::ZeroShares));
        }
        assert_eq!(v, before);
        assert_eq!(apply_redeem(&mut v, 1, 0).unwrap(), 2);
    }

    #[test]
    fn min_shares_blocks_partial_rounding_victim() {
        // Documented multi-victim limit (README): offset 1, attacker deposits 2 and donates 1.
        let mut v = vault(1, 1);
        apply_deposit(&mut v, 2, 0).unwrap();
        v.total_assets += 1;
        // A victim depositing 2 expects about 2 * 3 / 4 = 1.5 shares; asking for 2 rejects the bad fill.
        let before = v.clone();
        assert!(is(apply_deposit(&mut v, 2, 2).unwrap_err(), ShareVaultError::Slippage));
        assert_eq!(v, before);
        assert_eq!(apply_deposit(&mut v, 2, 1).unwrap(), 1);
    }

    #[test]
    fn slippage_bounds_on_all_ops() {
        let mut v = vault(1, 1000);
        assert_eq!(apply_deposit(&mut v, 1_000, 1_000_000).unwrap(), 1_000_000);
        assert!(is(apply_mint(&mut v, 1000, 0).unwrap_err(), ShareVaultError::Slippage));
        assert_eq!(apply_mint(&mut v, 1000, 2).unwrap(), 1);
        assert!(is(apply_withdraw(&mut v, 10, 0).unwrap_err(), ShareVaultError::Slippage));
        let burned = apply_withdraw(&mut v, 10, u64::MAX).unwrap();
        assert!(burned >= 10 * 1000);
        assert!(is(apply_redeem(&mut v, 1000, 2).unwrap_err(), ShareVaultError::Slippage));
        assert_eq!(apply_redeem(&mut v, 1000, 0).unwrap(), 1);
    }

    #[test]
    fn core_errors_map_through() {
        let mut v = vault(1, 1);
        assert!(is(apply_redeem(&mut v, 1, 0).unwrap_err(), ShareVaultError::InsufficientShares));
        assert!(is(apply_withdraw(&mut v, 1, u64::MAX).unwrap_err(), ShareVaultError::InsufficientAssets));
        v.total_assets = u64::MAX;
        v.total_shares = u64::MAX;
        assert!(is(apply_deposit(&mut v, 1, 0).unwrap_err(), ShareVaultError::MathOverflow));
    }

    #[test]
    fn handlers_match_core_exactly() {
        let mut v = vault(1, 7);
        let mut c = to_core(&v);
        for (i, amt) in [5u64, 9, 13, 2, 40, 7, 1].iter().enumerate() {
            let w = match i % 4 {
                0 => apply_deposit(&mut v, *amt, 0).ok().map(|_| sm::deposit(&c, *amt).unwrap().0),
                1 => apply_mint(&mut v, *amt, u64::MAX).ok().map(|_| sm::mint(&c, *amt).unwrap().0),
                2 => apply_withdraw(&mut v, *amt, u64::MAX).ok().map(|_| sm::withdraw(&c, *amt).unwrap().0),
                _ => apply_redeem(&mut v, *amt, 0).ok().map(|_| sm::redeem(&c, *amt).unwrap().0),
            };
            if let Some(n) = w {
                c = n;
            }
            assert_eq!(to_core(&v), c);
        }
    }

    /// Regression for Astra r2: initialize must store the signer as authority, or every
    /// `has_one = authority` check rejects it. Same approach as anchor-lang's own unit tests:
    /// hand-built `AccountInfo`s passed to the derived `Accounts::try_accounts`, which runs the
    /// owner, discriminator, `mut`, `Signer` and `has_one` checks without a Solana runtime.
    fn operate_accounts_ok(stored_authority: Pubkey, signer: Pubkey, signer_signs: bool) -> Result<()> {
        use std::collections::BTreeSet;
        let mut v = vault(1, 1000);
        init_vault(&mut v, stored_authority, 1, 1000).unwrap();
        let mut data = Vec::new();
        v.try_serialize(&mut data).unwrap();
        let (vault_key, program_id, system) = (Pubkey::new_unique(), crate::ID, Pubkey::default());
        let (mut l1, mut l2) = (1_000_000u64, 1_000_000u64);
        let mut empty: Vec<u8> = Vec::new();
        let infos = [
            AccountInfo::new(&vault_key, false, true, &mut l1, &mut data, &program_id, false, 0),
            AccountInfo::new(&signer, signer_signs, false, &mut l2, &mut empty, &system, false, 0),
        ];
        let mut slice: &[AccountInfo] = &infos;
        let mut bumps = OperateBumps::default();
        let mut reallocs = BTreeSet::new();
        Operate::try_accounts(&program_id, &mut slice, &[], &mut bumps, &mut reallocs).map(|_| ())
    }

    #[test]
    fn initialized_authority_passes_has_one() {
        let auth = Pubkey::new_unique();
        operate_accounts_ok(auth, auth, true).unwrap();
        // what the unfixed initialize produced: a zeroed authority, which rejects the real signer
        let has_one: Error = ErrorCode::ConstraintHasOne.into();
        let not_signer: Error = ErrorCode::AccountNotSigner.into();
        assert_eq!(operate_accounts_ok(Pubkey::default(), auth, true).unwrap_err(), has_one);
        assert_eq!(operate_accounts_ok(auth, Pubkey::new_unique(), true).unwrap_err(), has_one);
        assert_eq!(operate_accounts_ok(auth, auth, false).unwrap_err(), not_signer);
    }
}
