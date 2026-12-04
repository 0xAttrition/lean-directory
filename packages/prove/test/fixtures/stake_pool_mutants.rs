//! Buggy variants of the stake-pool functions. Each must be rejected by its spec, and each has a
//! concrete input where it differs from upstream (which is proven to equal the spec): see the
//! `counterexamples` test at the bottom, run by `cargo test` on the case-study crate with this module added.
use crate::state::{Fee, StakePool};

/// Fee::apply rounded down instead of up.
pub fn fee_floor(fee: &Fee, amt: u64) -> Option<u128> {
    if fee.denominator == 0 {
        return Some(0);
    }
    (amt as u128).checked_mul(fee.numerator as u128)?.checked_div(fee.denominator as u128)
}

/// Fee::apply without the zero-denominator guard.
pub fn fee_no_zero_guard(fee: &Fee, amt: u64) -> Option<u128> {
    let numerator = (amt as u128).checked_mul(fee.numerator as u128)?;
    let denominator = fee.denominator as u128;
    numerator.checked_add(denominator)?.checked_sub(1)?.checked_div(denominator)
}

/// Fee::apply adding the whole denominator (off-by-one ceiling).
pub fn fee_ceil_off_by_one(fee: &Fee, amt: u64) -> Option<u128> {
    if fee.denominator == 0 {
        return Some(0);
    }
    let numerator = (amt as u128).checked_mul(fee.numerator as u128)?;
    let denominator = fee.denominator as u128;
    numerator.checked_add(denominator)?.checked_div(denominator)
}

/// Deposit rounded up (favours the depositor).
pub fn dep_round_up(p: &StakePool, stake_lamports: u64) -> Option<u64> {
    if p.total_lamports == 0 || p.pool_token_supply == 0 {
        return Some(stake_lamports);
    }
    let n = (stake_lamports as u128).checked_mul(p.pool_token_supply as u128)?;
    let d = p.total_lamports as u128;
    u64::try_from(n.checked_add(d - 1)?.checked_div(d)?).ok()
}

/// Deposit with the price inverted (total and supply swapped).
pub fn dep_swapped(p: &StakePool, stake_lamports: u64) -> Option<u64> {
    if p.total_lamports == 0 || p.pool_token_supply == 0 {
        return Some(stake_lamports);
    }
    u64::try_from(
        (stake_lamports as u128)
            .checked_mul(p.total_lamports as u128)?
            .checked_div(p.pool_token_supply as u128)?,
    )
    .ok()
}

/// Deposit that saturates at u64::MAX instead of returning None.
pub fn dep_saturating(p: &StakePool, stake_lamports: u64) -> Option<u64> {
    if p.total_lamports == 0 || p.pool_token_supply == 0 {
        return Some(stake_lamports);
    }
    let q = (stake_lamports as u128)
        .checked_mul(p.pool_token_supply as u128)?
        .checked_div(p.total_lamports as u128)?;
    Some(if q > u64::MAX as u128 { u64::MAX } else { q as u64 })
}

/// Withdraw without the zero-supply guard.
pub fn wd_no_zero_guard(p: &StakePool, pool_tokens: u64) -> Option<u64> {
    let numerator = (pool_tokens as u128).checked_mul(p.total_lamports as u128)?;
    let denominator = p.pool_token_supply as u128;
    if numerator < denominator {
        Some(0)
    } else {
        u64::try_from(numerator.checked_div(denominator)?).ok()
    }
}

/// Withdraw with a truncating `as u64` in place of `u64::try_from`.
pub fn wd_truncating(p: &StakePool, pool_tokens: u64) -> Option<u64> {
    let numerator = (pool_tokens as u128).checked_mul(p.total_lamports as u128)?;
    let denominator = p.pool_token_supply as u128;
    if numerator < denominator || denominator == 0 {
        Some(0)
    } else {
        Some(numerator.checked_div(denominator)? as u64)
    }
}

/// Referral fee divided by 1000 instead of 100.
pub fn ref_divisor_1000(p: &StakePool, stake_deposit_fee: u64) -> Option<u64> {
    u64::try_from((stake_deposit_fee as u128).checked_mul(p.stake_referral_fee as u128)?.checked_div(1000u128)?).ok()
}

/// Referral fee with a truncating `as u64` in place of `u64::try_from`.
pub fn ref_truncating(p: &StakePool, stake_deposit_fee: u64) -> Option<u64> {
    Some((stake_deposit_fee as u128).checked_mul(p.stake_referral_fee as u128)?.checked_div(100u128)? as u64)
}

/// Epoch fee dilution divided by the whole pool, not the pool less the fee.
pub fn epoch_den_off_by_fee(p: &StakePool, reward_lamports: u64) -> Option<u64> {
    if reward_lamports == 0 {
        return Some(0);
    }
    let total_lamports = (p.total_lamports as u128).checked_add(reward_lamports as u128)?;
    let fee_lamports = p.epoch_fee.apply(reward_lamports)?;
    if total_lamports == fee_lamports || p.pool_token_supply == 0 {
        Some(reward_lamports)
    } else {
        u64::try_from((p.pool_token_supply as u128).checked_mul(fee_lamports)?.checked_div(total_lamports)?).ok()
    }
}

/// Epoch fee computed with a rounded-down fee instead of Fee::apply.
pub fn epoch_fee_floor(p: &StakePool, reward_lamports: u64) -> Option<u64> {
    if reward_lamports == 0 {
        return Some(0);
    }
    let total_lamports = (p.total_lamports as u128).checked_add(reward_lamports as u128)?;
    let fee_lamports = fee_floor(&p.epoch_fee, reward_lamports)?;
    if total_lamports == fee_lamports || p.pool_token_supply == 0 {
        Some(reward_lamports)
    } else {
        u64::try_from(
            (p.pool_token_supply as u128)
                .checked_mul(fee_lamports)?
                .checked_div(total_lamports.checked_sub(fee_lamports)?)?,
        )
        .ok()
    }
}

/// Lamports per pool token rounded down.
pub fn lpt_floor(p: &StakePool) -> Option<u64> {
    p.total_lamports.checked_div(p.pool_token_supply)
}

#[cfg(test)]
mod counterexamples {
    use super::*;

    const M: u64 = u64::MAX;
    fn fee(numerator: u64, denominator: u64) -> Fee {
        Fee { denominator, numerator }
    }
    fn pool(total_lamports: u64, pool_token_supply: u64, epoch_fee: Fee, referral: u8) -> StakePool {
        StakePool {
            total_lamports,
            pool_token_supply,
            epoch_fee,
            stake_deposit_fee: fee(0, 0),
            stake_withdrawal_fee: fee(0, 0),
            stake_referral_fee: referral,
            sol_deposit_fee: fee(0, 0),
            sol_referral_fee: referral,
            sol_withdrawal_fee: fee(0, 0),
        }
    }

    /// (mutant, upstream = spec value, mutant value): they must differ, and upstream must give the
    /// stated spec value. Printed so the table in RUNS.md can be checked against it.
    fn check<T: PartialEq + std::fmt::Debug>(name: &str, input: &str, spec: T, upstream: T, mutant: T) {
        println!("{name} | {input} | spec {spec:?} | mutant {mutant:?}");
        assert_eq!(upstream, spec, "{name}: upstream disagrees with the stated spec value");
        assert_ne!(mutant, spec, "{name}: not a counterexample");
    }

    #[test]
    fn every_mutant_differs_from_upstream() {
        let f = |n, d| fee(n, d);
        check("fee_floor", "fee 1/3, amt 1", Some(1), f(1, 3).apply(1), fee_floor(&f(1, 3), 1));
        check("fee_no_zero_guard", "fee 0/0, amt 5", Some(0), f(0, 0).apply(5), fee_no_zero_guard(&f(0, 0), 5));
        check("fee_ceil_off_by_one", "fee 1/2, amt 2", Some(1), f(1, 2).apply(2), fee_ceil_off_by_one(&f(1, 2), 2));
        let p = pool(3, 1, f(0, 0), 0);
        check("dep_round_up", "total 3, supply 1, lamports 1", Some(0), p.calc_pool_tokens_for_deposit(1), dep_round_up(&p, 1));
        let p = pool(2, 1, f(0, 0), 0);
        check("dep_swapped", "total 2, supply 1, lamports 1", Some(0), p.calc_pool_tokens_for_deposit(1), dep_swapped(&p, 1));
        let p = pool(1, M, f(0, 0), 0);
        check("dep_saturating", "total 1, supply u64::MAX, lamports u64::MAX", None, p.calc_pool_tokens_for_deposit(M), dep_saturating(&p, M));
        let p = pool(5, 0, f(0, 0), 0);
        check("wd_no_zero_guard", "total 5, supply 0, tokens 1", Some(0), p.calc_lamports_withdraw_amount(1), wd_no_zero_guard(&p, 1));
        let p = pool(M, 1, f(0, 0), 0);
        check("wd_truncating", "total u64::MAX, supply 1, tokens 2", None, p.calc_lamports_withdraw_amount(2), wd_truncating(&p, 2));
        let p = pool(0, 0, f(0, 0), 50);
        check("ref_divisor_1000", "referral 50%, fee 100", Some(50), p.calc_pool_tokens_stake_referral_fee(100), ref_divisor_1000(&p, 100));
        let p = pool(0, 0, f(0, 0), 255);
        check("ref_truncating", "referral 255%, fee u64::MAX", None, p.calc_pool_tokens_stake_referral_fee(M), ref_truncating(&p, M));
        let p = pool(100, 10_000, f(1, 10), 0);
        check("epoch_den_off_by_fee", "total 100, supply 10000, fee 1/10, reward 10", Some(91), p.calc_epoch_fee_amount(10), epoch_den_off_by_fee(&p, 10));
        let p = pool(9, 10, f(1, 3), 0);
        check("epoch_fee_floor", "total 9, supply 10, fee 1/3, reward 1", Some(1), p.calc_epoch_fee_amount(1), epoch_fee_floor(&p, 1));
        let p = pool(3, 2, f(0, 0), 0);
        check("lpt_floor", "total 3, supply 2", Some(2), p.get_lamports_per_pool_token(), lpt_floor(&p));
    }
}
