//! Buggy variants of the three amm-cp functions. Each must be rejected by its spec.
use crate::curve::calculator::{RoundDirection, TradingTokenResult};

const D: u128 = 1_000_000;

/// trading_fee without the intermediate-addition check: ceil via div + remainder bump.
/// Wider success domain than upstream, so it returns Some where the spec says None.
pub fn fee_no_add_check(amount: u128, trade_fee_rate: u64) -> Option<u128> {
    let p = amount.checked_mul(u128::from(trade_fee_rate))?;
    let q = p / D;
    if p % D != 0 { q.checked_add(1) } else { Some(q) }
}

/// trading_fee rounded down instead of up.
pub fn fee_floor(amount: u128, trade_fee_rate: u64) -> Option<u128> {
    amount.checked_mul(u128::from(trade_fee_rate))?.checked_div(D)
}

/// trading_fee that always fails.
pub fn fee_none(_amount: u128, _trade_fee_rate: u64) -> Option<u128> {
    None
}

/// swap output rounded up.
pub fn swap_round_up(input_amount: u128, input_vault_amount: u128, output_vault_amount: u128) -> u128 {
    let numerator = input_amount.checked_mul(output_vault_amount).unwrap();
    let denominator = input_vault_amount.checked_add(input_amount).unwrap();
    let q = numerator.checked_div(denominator).unwrap();
    if numerator % denominator != 0 { q.checked_add(1).unwrap() } else { q }
}

fn lp_core(
    lp: u128, supply: u128, v0: u128, v1: u128, dir: RoundDirection,
    floor_bump0: bool, bump0: bool, bump1: bool, guard_zero: bool, supply_fallback: bool,
) -> Option<TradingTokenResult> {
    let s = if supply_fallback && supply == 0 { 1 } else { supply };
    let p0 = lp.checked_mul(v0)?;
    let p1 = lp.checked_mul(v1)?;
    let mut a0 = p0.checked_div(s)?;
    let mut a1 = p1.checked_div(s)?;
    match dir {
        RoundDirection::Floor => {
            if floor_bump0 && p0.checked_rem(s)? > 0 { a0 = a0.checked_add(1)?; }
        }
        RoundDirection::Ceiling => {
            if bump0 && p0.checked_rem(s)? > 0 && (!guard_zero || a0 > 0) { a0 = a0.checked_add(1)?; }
            if bump1 && p1.checked_rem(s)? > 0 && (!guard_zero || a1 > 0) { a1 = a1.checked_add(1)?; }
        }
    }
    Some(TradingTokenResult { token_0_amount: a0, token_1_amount: a1 })
}

/// Ceiling forgets token 0's increment.
pub fn lp_no_bump0(lp: u128, s: u128, v0: u128, v1: u128, d: RoundDirection) -> Option<TradingTokenResult> {
    lp_core(lp, s, v0, v1, d, false, false, true, true, false)
}
/// Ceiling forgets token 1's increment.
pub fn lp_no_bump1(lp: u128, s: u128, v0: u128, v1: u128, d: RoundDirection) -> Option<TradingTokenResult> {
    lp_core(lp, s, v0, v1, d, false, true, false, true, false)
}
/// Floor rounds token 0 up.
pub fn lp_floor_rounds_up(lp: u128, s: u128, v0: u128, v1: u128, d: RoundDirection) -> Option<TradingTokenResult> {
    lp_core(lp, s, v0, v1, d, true, true, true, true, false)
}
/// Zero supply treated as 1 instead of failing.
pub fn lp_zero_supply(lp: u128, s: u128, v0: u128, v1: u128, d: RoundDirection) -> Option<TradingTokenResult> {
    lp_core(lp, s, v0, v1, d, false, true, true, true, true)
}
/// Sub-unit ratios bumped from 0 to 1 (zero guard dropped).
pub fn lp_sub_unit(lp: u128, s: u128, v0: u128, v1: u128, d: RoundDirection) -> Option<TradingTokenResult> {
    lp_core(lp, s, v0, v1, d, false, true, true, false, false)
}
/// Always fails.
pub fn lp_none(_lp: u128, _s: u128, _v0: u128, _v1: u128, _d: RoundDirection) -> Option<TradingTokenResult> {
    None
}

#[cfg(test)]
mod examples {
    use super::*;
    use crate::curve::{constant_product::ConstantProductCurve as C, fees::Fees};
    const M: u128 = u128::MAX;
    fn lp(f: fn(u128, u128, u128, u128, RoundDirection) -> Option<TradingTokenResult>, a: u128, s: u128, v0: u128, v1: u128, d: RoundDirection) -> Option<(u128, u128)> {
        f(a, s, v0, v1, d).map(|r| (r.token_0_amount, r.token_1_amount))
    }
    fn up(a: u128, s: u128, v0: u128, v1: u128, d: RoundDirection) -> Option<(u128, u128)> {
        C::lp_tokens_to_trading_tokens(a, s, v0, v1, d).map(|r| (r.token_0_amount, r.token_1_amount))
    }
    #[test]
    fn print_examples() {
        // Positive examples (upstream), with the spec value computed by hand in the comment.
        println!("POS fee(1_000_000, 2500) = {:?}  spec ceil(2.5e9/1e6)=2500", Fees::trading_fee(1_000_000, 2500));
        println!("POS fee(1001, 2500) = {:?}  spec ceil(2502500/1e6)=3", Fees::trading_fee(1001, 2500));
        println!("POS fee(0, 2500) = {:?}  spec 0", Fees::trading_fee(0, 2500));
        println!("POS fee(u64max, u64max) = {:?}  in domain", Fees::trading_fee(u64::MAX as u128, u64::MAX));
        println!("POS fee(M, 1) = {:?}  spec None (M+1e6 > M)", Fees::trading_fee(M, 1));
        println!("POS swap(100, 1000, 2000) = {}  spec floor(100*2000/1100)=181", C::swap_base_input_without_fees(100, 1000, 2000));
        println!("POS swap(5, 0, 7) = {}  spec floor(35/5)=7", C::swap_base_input_without_fees(5, 0, 7));
        println!("POS lp floor(3,10,7,5) = {:?}  spec (2,1)", up(3, 10, 7, 5, RoundDirection::Floor));
        println!("POS lp ceil(3,10,7,5) = {:?}  spec (3,2)", up(3, 10, 7, 5, RoundDirection::Ceiling));
        println!("POS lp ceil(1,10,7,5) = {:?}  spec (0,0) floor-zero kept", up(1, 10, 7, 5, RoundDirection::Ceiling));
        println!("POS lp ceil(M,2,1,1) = {:?}  spec (M/2+1, M/2+1)", up(M, 2, 1, 1, RoundDirection::Ceiling));
        println!("POS lp(1,0,1,1) = {:?}  spec None (supply 0)", up(1, 0, 1, 1, RoundDirection::Floor));
        // Counterexamples: mutant differs from the spec on this input.
        let big = M - 999_999 + 1; // amount * 1 + 1e6 overflows; true fee fits
        println!("CEX fee_no_add_check({big}, 1) = {:?} upstream {:?}", fee_no_add_check(big, 1), Fees::trading_fee(big, 1));
        println!("CEX fee_floor(1001, 2500) = {:?} upstream {:?}", fee_floor(1001, 2500), Fees::trading_fee(1001, 2500));
        println!("CEX fee_none(1, 1) = {:?} upstream {:?}", fee_none(1, 1), Fees::trading_fee(1, 1));
        println!("CEX swap_round_up(100, 1000, 2000) = {} upstream {}", swap_round_up(100, 1000, 2000), C::swap_base_input_without_fees(100, 1000, 2000));
        println!("CEX lp_no_bump0 ceil(3,10,7,5) = {:?} upstream {:?}", lp(lp_no_bump0, 3, 10, 7, 5, RoundDirection::Ceiling), up(3, 10, 7, 5, RoundDirection::Ceiling));
        println!("CEX lp_no_bump1 ceil(3,10,7,5) = {:?} upstream {:?}", lp(lp_no_bump1, 3, 10, 7, 5, RoundDirection::Ceiling), up(3, 10, 7, 5, RoundDirection::Ceiling));
        println!("CEX lp_floor_rounds_up floor(3,10,7,5) = {:?} upstream {:?}", lp(lp_floor_rounds_up, 3, 10, 7, 5, RoundDirection::Floor), up(3, 10, 7, 5, RoundDirection::Floor));
        println!("CEX lp_zero_supply(1,0,1,1) = {:?} upstream {:?}", lp(lp_zero_supply, 1, 0, 1, 1, RoundDirection::Floor), up(1, 0, 1, 1, RoundDirection::Floor));
        println!("CEX lp_sub_unit ceil(1,10,7,5) = {:?} upstream {:?}", lp(lp_sub_unit, 1, 10, 7, 5, RoundDirection::Ceiling), up(1, 10, 7, 5, RoundDirection::Ceiling));
        println!("CEX lp_none floor(3,10,7,5) = {:?} upstream {:?}", lp(lp_none, 3, 10, 7, 5, RoundDirection::Floor), up(3, 10, 7, 5, RoundDirection::Floor));
    }
}
