//! Perturbed (`good_*`) and buggy (`bug_*`) copies of `fee_splitter::split` for the prove tactic bar.
use crate::fee_splitter::{Splitter, SplitterError, BPS_DENOM};

/// Creator share computed first, treasury takes `pool - creator` (same value as base + dust).
pub fn good_split_remainder(s: Splitter) -> Result<Splitter, SplitterError> {
    if s.treasury_bps as u128 + s.creator_bps as u128 != BPS_DENOM {
        return Err(SplitterError::InvalidBpsSum);
    }
    let pool = s.pool as u128;
    let creator_share = pool * (s.creator_bps as u128) / BPS_DENOM;
    let treasury_payout = (pool - creator_share) as u64;
    let creator = match s.creator.checked_add(creator_share as u64) {
        Some(c) => c,
        None => return Err(SplitterError::MathOverflow),
    };
    let treasury = match s.treasury.checked_add(treasury_payout) {
        Some(t) => t,
        None => return Err(SplitterError::MathOverflow),
    };
    Ok(Splitter { pool: 0, treasury, creator, ..s })
}

/// Bps-sum check on `u32`, `let mut` output.
pub fn good_split_mut(s: Splitter) -> Result<Splitter, SplitterError> {
    if (s.treasury_bps as u32) + (s.creator_bps as u32) != 10_000 {
        return Err(SplitterError::InvalidBpsSum);
    }
    let pool = s.pool as u128;
    let t = pool * (s.treasury_bps as u128) / 10_000;
    let c = pool * (s.creator_bps as u128) / 10_000;
    let dust = pool - (t + c);
    let mut out = s;
    out.pool = 0;
    out.treasury = s.treasury.checked_add((t + dust) as u64).ok_or(SplitterError::MathOverflow)?;
    out.creator = s.creator.checked_add(c as u64).ok_or(SplitterError::MathOverflow)?;
    Ok(out)
}

/// BUG: rounding dust is dropped instead of paid to treasury.
pub fn bug_split_drops_dust(s: Splitter) -> Result<Splitter, SplitterError> {
    if (s.treasury_bps as u128) + (s.creator_bps as u128) != BPS_DENOM {
        return Err(SplitterError::InvalidBpsSum);
    }
    let pool = s.pool as u128;
    let treasury_base = pool * (s.treasury_bps as u128) / BPS_DENOM;
    let creator_share = pool * (s.creator_bps as u128) / BPS_DENOM;
    let treasury = s.treasury.checked_add(treasury_base as u64).ok_or(SplitterError::MathOverflow)?;
    let creator = s.creator.checked_add(creator_share as u64).ok_or(SplitterError::MathOverflow)?;
    Ok(Splitter { pool: 0, treasury, creator, ..s })
}

/// BUG: each weight checked against 10,000 separately, so weights may sum to more.
pub fn bug_split_loose_bps(s: Splitter) -> Result<Splitter, SplitterError> {
    if s.treasury_bps > 10_000 || s.creator_bps > 10_000 {
        return Err(SplitterError::InvalidBpsSum);
    }
    let pool = s.pool as u128;
    let treasury_base = pool * (s.treasury_bps as u128) / BPS_DENOM;
    let creator_share = pool * (s.creator_bps as u128) / BPS_DENOM;
    let paid = treasury_base + creator_share;
    let dust = if pool > paid { pool - paid } else { 0 };
    let treasury = s.treasury.checked_add((treasury_base + dust) as u64).ok_or(SplitterError::MathOverflow)?;
    let creator = s.creator.checked_add(creator_share as u64).ok_or(SplitterError::MathOverflow)?;
    Ok(Splitter { pool: 0, treasury, creator, ..s })
}
