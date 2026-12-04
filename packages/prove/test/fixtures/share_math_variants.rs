//! Perturbed (`good_*`) and buggy (`bug_*`) copies of share-math-core `deposit` / `redeem`.
//! Appended to a scratch copy of packages/share-math/rust-core by the prove tests.
use crate::{mul_div_ceil, mul_div_floor, ShareMathError, Vault};

/// Share computation inlined with `match` instead of `?`.
pub fn good_deposit_inline(v: &Vault, assets: u64) -> Result<(Vault, u64), ShareMathError> {
    let supply = v.total_shares as u128 + v.v_shares as u128;
    let backing = v.total_assets as u128 + v.v_assets as u128;
    let shares = match mul_div_floor(assets as u128, supply, backing) {
        Some(s) => s,
        None => return Err(ShareMathError::MathOverflow),
    };
    if shares == 0 {
        return Err(ShareMathError::ZeroShares);
    }
    let total_assets = match v.total_assets.checked_add(assets) {
        Some(a) => a,
        None => return Err(ShareMathError::MathOverflow),
    };
    let total_shares = match v.total_shares.checked_add(shares) {
        Some(s) => s,
        None => return Err(ShareMathError::MathOverflow),
    };
    Ok((Vault { total_assets, total_shares, ..*v }, shares))
}

/// Preview computed before the supply check, mutable copy.
pub fn good_redeem_reordered(v: &Vault, shares: u64) -> Result<(Vault, u64), ShareMathError> {
    let assets = crate::preview_redeem(v, shares).ok_or(ShareMathError::MathOverflow)?;
    if shares > v.total_shares || assets > v.total_assets {
        return Err(ShareMathError::InsufficientShares);
    }
    let mut next = *v;
    next.total_assets -= assets;
    next.total_shares -= shares;
    Ok((next, assets))
}

/// BUG: deposit rounds shares up, letting a depositor mint value from the vault.
pub fn bug_deposit_rounds_up(v: &Vault, assets: u64) -> Result<(Vault, u64), ShareMathError> {
    let supply = v.total_shares as u128 + v.v_shares as u128;
    let backing = v.total_assets as u128 + v.v_assets as u128;
    let shares = mul_div_ceil(assets as u128, supply, backing).ok_or(ShareMathError::MathOverflow)?;
    if shares == 0 {
        return Err(ShareMathError::ZeroShares);
    }
    let next = Vault {
        total_assets: v.total_assets.checked_add(assets).ok_or(ShareMathError::MathOverflow)?,
        total_shares: v.total_shares.checked_add(shares).ok_or(ShareMathError::MathOverflow)?,
        ..*v
    };
    Ok((next, shares))
}

/// BUG: redeem rounds the payout up.
pub fn bug_redeem_rounds_up(v: &Vault, shares: u64) -> Result<(Vault, u64), ShareMathError> {
    if shares > v.total_shares {
        return Err(ShareMathError::InsufficientShares);
    }
    let backing = v.total_assets as u128 + v.v_assets as u128;
    let supply = v.total_shares as u128 + v.v_shares as u128;
    let assets = mul_div_ceil(shares as u128, backing, supply).ok_or(ShareMathError::MathOverflow)?;
    if assets > v.total_assets {
        return Err(ShareMathError::InsufficientAssets);
    }
    Ok((Vault { total_assets: v.total_assets - assets, total_shares: v.total_shares - shares, ..*v }, assets))
}

/// BUG: zero-share deposits are accepted (the donation attack's victim path).
pub fn bug_deposit_allows_zero(v: &Vault, assets: u64) -> Result<(Vault, u64), ShareMathError> {
    let shares = crate::preview_deposit(v, assets).ok_or(ShareMathError::MathOverflow)?;
    let next = Vault {
        total_assets: v.total_assets.checked_add(assets).ok_or(ShareMathError::MathOverflow)?,
        total_shares: v.total_shares.checked_add(shares).ok_or(ShareMathError::MathOverflow)?,
        ..*v
    };
    Ok((next, shares))
}
