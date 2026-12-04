//! Lean: `VaultSpecs.FeeSplitter`.

/// Basis-point denominator (100% = 10,000 bps).
pub const BPS_DENOM: u128 = 10_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Splitter {
    pub treasury_bps: u16,
    pub creator_bps: u16,
    pub pool: u64,
    pub treasury: u64,
    pub creator: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitterError {
    InvalidBpsSum,
    MathOverflow,
}

/// New splitter with an empty pool. Rejects weights that do not sum to exactly 10,000 bps.
pub fn initialize(treasury_bps: u16, creator_bps: u16) -> Result<Splitter, SplitterError> {
    if (treasury_bps as u128) + (creator_bps as u128) != BPS_DENOM {
        return Err(SplitterError::InvalidBpsSum);
    }
    Ok(Splitter { treasury_bps, creator_bps, pool: 0, treasury: 0, creator: 0 })
}

/// Empty `pool` into treasury and creator; floor-division dust goes to treasury.
/// Lean: `VaultSpecs.FeeSplitter.split`; errors beyond the spec only when a balance would pass `u64::MAX`.
pub fn split(s: Splitter) -> Result<Splitter, SplitterError> {
    if (s.treasury_bps as u128) + (s.creator_bps as u128) != BPS_DENOM {
        return Err(SplitterError::InvalidBpsSum);
    }
    let pool = s.pool as u128;
    let treasury_base = pool.checked_mul(s.treasury_bps as u128).ok_or(SplitterError::MathOverflow)? / BPS_DENOM;
    let creator_share = pool.checked_mul(s.creator_bps as u128).ok_or(SplitterError::MathOverflow)? / BPS_DENOM;
    let paid = treasury_base.checked_add(creator_share).ok_or(SplitterError::MathOverflow)?;
    let dust = pool.checked_sub(paid).ok_or(SplitterError::MathOverflow)?;
    // Both payouts are at most `pool`, which came from a u64, so these casts never truncate.
    let treasury_payout = (treasury_base + dust) as u64;
    let creator_payout = creator_share as u64;
    let treasury = s.treasury.checked_add(treasury_payout).ok_or(SplitterError::MathOverflow)?;
    let creator = s.creator.checked_add(creator_payout).ok_or(SplitterError::MathOverflow)?;
    Ok(Splitter { pool: 0, treasury, creator, ..s })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn splitter(t: u16, c: u16, pool: u64) -> Splitter {
        Splitter { treasury_bps: t, creator_bps: c, pool, treasury: 0, creator: 0 }
    }

    #[test]
    fn dust_goes_to_treasury_and_lamports_are_conserved() {
        let out = split(splitter(5_000, 5_000, 1)).unwrap();
        assert_eq!((out.pool, out.treasury, out.creator), (0, 1, 0));
        let out = split(splitter(3_333, 6_667, 1_000_003)).unwrap();
        assert_eq!(out.treasury + out.creator, 1_000_003);
        assert_eq!(out.creator, 1_000_003 * 6_667 / 10_000);
    }

    #[test]
    fn rejects_bad_bps_and_overflow() {
        assert_eq!(initialize(6_000, 6_000), Err(SplitterError::InvalidBpsSum));
        assert_eq!(split(splitter(6_000, 6_000, 10)), Err(SplitterError::InvalidBpsSum));
        let full = Splitter { treasury: u64::MAX, ..splitter(10_000, 0, 1) };
        assert_eq!(split(full), Err(SplitterError::MathOverflow));
        assert_eq!(split(splitter(10_000, 0, u64::MAX)).unwrap().treasury, u64::MAX);
    }
}
