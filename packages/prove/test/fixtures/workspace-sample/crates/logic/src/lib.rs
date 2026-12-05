//! Vault share deposit and redeem (Lean `ShareMath.deposit` / `ShareMath.redeem`), with the
//! multiply-divide helper in the sibling crate `math-util`.
#![forbid(unsafe_code)]

use math_util::mul_div_floor;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Vault {
    pub total_assets: u64,
    pub total_shares: u64,
    pub v_assets: u64,
    pub v_shares: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShareMathError {
    MathOverflow,
    ZeroShares,
    InsufficientAssets,
    InsufficientShares,
}

use ShareMathError::*;

fn va(v: &Vault) -> u128 {
    v.total_assets as u128 + v.v_assets as u128
}

fn vs(v: &Vault) -> u128 {
    v.total_shares as u128 + v.v_shares as u128
}

pub fn preview_deposit(v: &Vault, assets: u64) -> Option<u64> {
    mul_div_floor(assets as u128, vs(v), va(v))
}

pub fn preview_redeem(v: &Vault, shares: u64) -> Option<u64> {
    mul_div_floor(shares as u128, va(v), vs(v))
}

pub fn deposit(v: &Vault, assets: u64) -> Result<(Vault, u64), ShareMathError> {
    let shares = preview_deposit(v, assets).ok_or(MathOverflow)?;
    if shares == 0 {
        return Err(ZeroShares);
    }
    let next = Vault {
        total_assets: v.total_assets.checked_add(assets).ok_or(MathOverflow)?,
        total_shares: v.total_shares.checked_add(shares).ok_or(MathOverflow)?,
        ..*v
    };
    Ok((next, shares))
}

pub fn redeem(v: &Vault, shares: u64) -> Result<(Vault, u64), ShareMathError> {
    if shares > v.total_shares {
        return Err(InsufficientShares);
    }
    let assets = preview_redeem(v, shares).ok_or(MathOverflow)?;
    if assets > v.total_assets {
        return Err(InsufficientAssets);
    }
    let next = Vault {
        total_assets: v.total_assets - assets,
        total_shares: v.total_shares - shares,
        ..*v
    };
    Ok((next, assets))
}
