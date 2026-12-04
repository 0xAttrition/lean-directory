# Extraction record

Source: https://github.com/raydium-io/raydium-cp-swap at commit `3d69122790e97cd6aff24e8ba95940793773f58c`, files under `programs/cp-swap/src/`. Licence: Apache-2.0 (copy in `LICENSE`, attribution in `NOTICE`).

The crate keeps upstream's module layout (`curve/`, `utils/`), so every `use` line compiles unchanged. It has no dependencies. Run `cargo check` in `crate/` to confirm.

| File in `crate/` | Upstream file | Upstream lines kept | Upstream git blob id |
|---|---|---|---|
| `src/curve/fees.rs` | `curve/fees.rs` | all (1-100), identical | `d147b6994c3e4f63c92471bec779d009be1fe84b` |
| `src/curve/mod.rs` | `curve/mod.rs` | all (1-9), identical | `1614a0afa36245a9a8193b0be686ff20bea32485` |
| `src/curve/constant_product.rs` | `curve/constant_product.rs` | 1-91 (the `#[cfg(test)]` module from line 93 is left out) | `7b98d67bcbc7525d825a651db467554e1dc18b71` |
| `src/curve/calculator.rs` | `curve/calculator.rs` | 1, 26-35 (`RoundDirection`), 48-55 (`TradingTokenResult`) | `015b5d1c55e6e4d0c3cb96814254993ea591a7c3` |
| `src/utils/mod.rs` | `utils/mod.rs` | 2, 6 (the `math` module only) | `43cda1cfe2866adaea34517f9b38c34bdb22f32b` |
| `src/utils/math.rs` | `utils/math.rs` | 13-27 (`CheckedCeilDiv` and its `u128` impl; the `uint` import and `U128`/`U256` types are left out) | `78d8b6b0f8368d2c8873c8084b1df47ca8b113f9` |
| `src/lib.rs` | none (written for this crate) | | |
| `Cargo.toml` | none (written for this crate) | | |

Every kept declaration is complete and byte-identical to upstream. The only differences are whole lines left out, shown below as `diff -u` from the upstream file to the crate file. `.gitattributes` marks `docs/case-studies/**/crate/**` as `-text` so a Windows checkout keeps the bytes.

To check by hand: download each upstream file at the commit, run `git hash-object <file>` and compare with the blob id above, then run the same `diff -u` and compare with the output below.

`src/lib.rs`:

```rust
pub mod curve;
pub mod utils;
```

## diff -u

```diff
--- upstream/programs/cp-swap/src/curve/calculator.rs
+++ crate/src/curve/calculator.rs
@@ -1,28 +1,5 @@
 //! Swap calculations
 
-use crate::curve::{constant_product::ConstantProductCurve, fees::Fees};
-use anchor_lang::prelude::*;
-use {crate::error::ErrorCode, std::fmt::Debug};
-
-/// Helper function for mapping to ErrorCode::CalculationFailure
-pub fn map_zero_to_none(x: u128) -> Option<u128> {
-    if x == 0 {
-        None
-    } else {
-        Some(x)
-    }
-}
-
-/// The direction of a trade, since curves can be specialized to treat each
-/// token differently (by adding offsets or weights)
-#[derive(Clone, Copy, Debug, PartialEq)]
-pub enum TradeDirection {
-    /// Input token 0, output token 1
-    ZeroForOne,
-    /// Input token 1, output token 0
-    OneForZero,
-}
-
 /// The direction to round.  Used for pool token to trading token conversions to
 /// avoid losing value on any deposit or withdrawal.
 #[repr(C)]
@@ -34,17 +11,6 @@
     Ceiling,
 }
 
-impl TradeDirection {
-    /// Given a trade direction, gives the opposite direction of the trade, so
-    /// A to B becomes B to A, and vice versa
-    pub fn opposite(&self) -> TradeDirection {
-        match self {
-            TradeDirection::ZeroForOne => TradeDirection::OneForZero,
-            TradeDirection::OneForZero => TradeDirection::ZeroForOne,
-        }
-    }
-}
-
 /// Encodes results of depositing both sides at once
 #[derive(Debug, PartialEq)]
 pub struct TradingTokenResult {
@@ -53,339 +19,3 @@
     /// Amount of token B
     pub token_1_amount: u128,
 }
-
-/// Encodes all results of swapping from a source token to a destination token
-#[derive(Debug, PartialEq)]
-pub struct SwapResult {
-    /// The new amount in the input token vault, excluding  trade fees
-    pub new_input_vault_amount: u128,
-    /// The new amount in the output token vault, excluding trade fees
-    pub new_output_vault_amount: u128,
-    /// User's input amount, including trade fees, excluding transfer fees
-    pub input_amount: u128,
-    /// The amount to be transfer to user, including transfer fees
-    pub output_amount: u128,
-    /// Amount of input tokens going to pool holders
-    pub trade_fee: u128,
-    /// Amount of input tokens going to protocol
-    pub protocol_fee: u128,
-    /// Amount of input tokens going to protocol team
-    pub fund_fee: u128,
-    /// Amount of fee tokens going to creator
-    pub creator_fee: u128,
-}
-
-/// Concrete struct to wrap around the trait object which performs calculation.
-#[derive(Clone, Debug, Default, PartialEq)]
-pub struct CurveCalculator {}
-
-impl CurveCalculator {
-    pub fn validate_supply(token_0_amount: u64, token_1_amount: u64) -> Result<()> {
-        if token_0_amount == 0 {
-            return Err(ErrorCode::EmptySupply.into());
-        }
-        if token_1_amount == 0 {
-            return Err(ErrorCode::EmptySupply.into());
-        }
-        Ok(())
-    }
-
-    /// Subtract fees and calculate how much destination token will be provided
-    /// given an amount of source token.
-    pub fn swap_base_input(
-        input_amount: u128,
-        input_vault_amount: u128,
-        output_vault_amount: u128,
-        trade_fee_rate: u64,
-        creator_fee_rate: u64,
-        protocol_fee_rate: u64,
-        fund_fee_rate: u64,
-        is_creator_fee_on_input: bool,
-    ) -> Option<SwapResult> {
-        let mut creator_fee = 0;
-        let trade_fee: u128;
-
-        let input_amount_less_fees = if is_creator_fee_on_input {
-            let total_fee = Fees::trading_fee(input_amount, trade_fee_rate + creator_fee_rate)?;
-            creator_fee = Fees::split_creator_fee(total_fee, trade_fee_rate, creator_fee_rate)?;
-            trade_fee = total_fee - creator_fee;
-            input_amount.checked_sub(total_fee)?
-        } else {
-            trade_fee = Fees::trading_fee(input_amount, trade_fee_rate)?;
-            input_amount.checked_sub(trade_fee)?
-        };
-        let protocol_fee = Fees::protocol_fee(trade_fee, protocol_fee_rate)?;
-        let fund_fee = Fees::fund_fee(trade_fee, fund_fee_rate)?;
-
-        let output_amount_swapped = ConstantProductCurve::swap_base_input_without_fees(
-            input_amount_less_fees,
-            input_vault_amount,
-            output_vault_amount,
-        );
-
-        let output_amount = if is_creator_fee_on_input {
-            output_amount_swapped
-        } else {
-            creator_fee = Fees::creator_fee(output_amount_swapped, creator_fee_rate)?;
-            output_amount_swapped.checked_sub(creator_fee)?
-        };
-
-        Some(SwapResult {
-            new_input_vault_amount: input_vault_amount.checked_add(input_amount_less_fees)?,
-            new_output_vault_amount: output_vault_amount.checked_sub(output_amount_swapped)?,
-            input_amount,
-            output_amount,
-            trade_fee,
-            protocol_fee,
-            fund_fee,
-            creator_fee,
-        })
-    }
-
-    pub fn swap_base_output(
-        output_amount: u128,
-        input_vault_amount: u128,
-        output_vault_amount: u128,
-        trade_fee_rate: u64,
-        creator_fee_rate: u64,
-        protocol_fee_rate: u64,
-        fund_fee_rate: u64,
-        is_creator_fee_on_input: bool,
-    ) -> Option<SwapResult> {
-        let trade_fee: u128;
-        let mut creator_fee = 0;
-
-        let actual_output_amount = if is_creator_fee_on_input {
-            output_amount
-        } else {
-            let out_amount_with_creator_fee =
-                Fees::calculate_pre_fee_amount(output_amount, creator_fee_rate)?;
-            creator_fee = out_amount_with_creator_fee - output_amount;
-            out_amount_with_creator_fee
-        };
-
-        let input_amount_swapped = ConstantProductCurve::swap_base_output_without_fees(
-            actual_output_amount,
-            input_vault_amount,
-            output_vault_amount,
-        );
-
-        let input_amount = if is_creator_fee_on_input {
-            let input_amount_with_fee = Fees::calculate_pre_fee_amount(
-                input_amount_swapped,
-                trade_fee_rate + creator_fee_rate,
-            )
-            .unwrap();
-            let total_fee = input_amount_with_fee - input_amount_swapped;
-            creator_fee = Fees::split_creator_fee(total_fee, trade_fee_rate, creator_fee_rate)?;
-            trade_fee = total_fee - creator_fee;
-            input_amount_with_fee
-        } else {
-            let input_amount_with_fee =
-                Fees::calculate_pre_fee_amount(input_amount_swapped, trade_fee_rate).unwrap();
-            trade_fee = input_amount_with_fee - input_amount_swapped;
-            input_amount_with_fee
-        };
-        let protocol_fee = Fees::protocol_fee(trade_fee, protocol_fee_rate)?;
-        let fund_fee = Fees::fund_fee(trade_fee, fund_fee_rate)?;
-        Some(SwapResult {
-            new_input_vault_amount: input_vault_amount.checked_add(input_amount_swapped)?,
-            new_output_vault_amount: output_vault_amount.checked_sub(actual_output_amount)?,
-            input_amount,
-            output_amount,
-            trade_fee,
-            protocol_fee,
-            fund_fee,
-            creator_fee,
-        })
-    }
-
-    /// Get the amount of trading tokens for the given amount of pool tokens,
-    /// provided the total trading tokens and supply of pool tokens.
-    pub fn lp_tokens_to_trading_tokens(
-        lp_token_amount: u128,
-        lp_token_supply: u128,
-        token_0_vault_amount: u128,
-        token_1_vault_amount: u128,
-        round_direction: RoundDirection,
-    ) -> Option<TradingTokenResult> {
-        ConstantProductCurve::lp_tokens_to_trading_tokens(
-            lp_token_amount,
-            lp_token_supply,
-            token_0_vault_amount,
-            token_1_vault_amount,
-            round_direction,
-        )
-    }
-}
-
-/// Test helpers for curves
-#[cfg(test)]
-pub mod test {
-    use {
-        super::*, proptest::prelude::*, spl_math::precise_number::PreciseNumber,
-        spl_math::uint::U256,
-    };
-
-    /// The epsilon for most curves when performing the conversion test,
-    /// comparing a one-sided deposit to a swap + deposit.
-    pub const CONVERSION_BASIS_POINTS_GUARANTEE: u128 = 50;
-
-    /// Calculates the total normalized value of the curve given the liquidity
-    /// parameters.
-    ///
-    /// The constant product implementation for this function gives the square root
-    /// of the Uniswap invariant.
-    pub fn normalized_value(
-        swap_token_a_amount: u128,
-        swap_token_b_amount: u128,
-    ) -> Option<PreciseNumber> {
-        let swap_token_a_amount = PreciseNumber::new(swap_token_a_amount)?;
-        let swap_token_b_amount = PreciseNumber::new(swap_token_b_amount)?;
-        swap_token_a_amount
-            .checked_mul(&swap_token_b_amount)?
-            .sqrt()
-    }
-
-    /// Test function checking that a swap never reduces the overall value of
-    /// the pool.
-    ///
-    /// Since curve calculations use unsigned integers, there is potential for
-    /// truncation at some point, meaning a potential for value to be lost in
-    /// either direction if too much is given to the swapper.
-    ///
-    /// This test guarantees that the relative change in value will be at most
-    /// 1 normalized token, and that the value will never decrease from a trade.
-    pub fn check_curve_value_from_swap(
-        source_token_amount: u128,
-        swap_source_amount: u128,
-        swap_destination_amount: u128,
-        trade_direction: TradeDirection,
-    ) {
-        let destination_amount_swapped = ConstantProductCurve::swap_base_input_without_fees(
-            source_token_amount,
-            swap_source_amount,
-            swap_destination_amount,
-        );
-
-        let (swap_token_0_amount, swap_token_1_amount) = match trade_direction {
-            TradeDirection::ZeroForOne => (swap_source_amount, swap_destination_amount),
-            TradeDirection::OneForZero => (swap_destination_amount, swap_source_amount),
-        };
-        let previous_value = swap_token_0_amount
-            .checked_mul(swap_token_1_amount)
-            .unwrap();
-
-        let new_swap_source_amount = swap_source_amount.checked_add(source_token_amount).unwrap();
-        let new_swap_destination_amount = swap_destination_amount
-            .checked_sub(destination_amount_swapped)
-            .unwrap();
-        let (swap_token_0_amount, swap_token_1_amount) = match trade_direction {
-            TradeDirection::ZeroForOne => (new_swap_source_amount, new_swap_destination_amount),
-            TradeDirection::OneForZero => (new_swap_destination_amount, new_swap_source_amount),
-        };
-
-        let new_value = swap_token_0_amount
-            .checked_mul(swap_token_1_amount)
-            .unwrap();
-        assert!(new_value >= previous_value);
-    }
-
-    /// Test function checking that a deposit never reduces the value of pool
-    /// tokens.
-    ///
-    /// Since curve calculations use unsigned integers, there is potential for
-    /// truncation at some point, meaning a potential for value to be lost if
-    /// too much is given to the depositor.
-    pub fn check_pool_value_from_deposit(
-        lp_token_amount: u128,
-        lp_token_supply: u128,
-        swap_token_0_amount: u128,
-        swap_token_1_amount: u128,
-    ) {
-        let deposit_result = CurveCalculator::lp_tokens_to_trading_tokens(
-            lp_token_amount,
-            lp_token_supply,
-            swap_token_0_amount,
-            swap_token_1_amount,
-            RoundDirection::Ceiling,
-        )
-        .unwrap();
-        let new_swap_token_0_amount = swap_token_0_amount + deposit_result.token_0_amount;
-        let new_swap_token_1_amount = swap_token_1_amount + deposit_result.token_1_amount;
-        let new_lp_token_supply = lp_token_supply + lp_token_amount;
-
-        // the following inequality must hold:
-        // new_token_a / new_pool_token_supply >= token_a / pool_token_supply
-        // which reduces to:
-        // new_token_a * pool_token_supply >= token_a * new_pool_token_supply
-
-        // These numbers can be just slightly above u64 after the deposit, which
-        // means that their multiplication can be just above the range of u128.
-        // For ease of testing, we bump these up to U256.
-        let lp_token_supply = U256::from(lp_token_supply);
-        let new_lp_token_supply = U256::from(new_lp_token_supply);
-        let swap_token_0_amount = U256::from(swap_token_0_amount);
-        let new_swap_token_0_amount = U256::from(new_swap_token_0_amount);
-        let swap_token_b_amount = U256::from(swap_token_1_amount);
-        let new_swap_token_b_amount = U256::from(new_swap_token_1_amount);
-
-        assert!(
-            new_swap_token_0_amount * lp_token_supply >= swap_token_0_amount * new_lp_token_supply
-        );
-        assert!(
-            new_swap_token_b_amount * lp_token_supply >= swap_token_b_amount * new_lp_token_supply
-        );
-    }
-
-    /// Test function checking that a withdraw never reduces the value of pool
-    /// tokens.
-    ///
-    /// Since curve calculations use unsigned integers, there is potential for
-    /// truncation at some point, meaning a potential for value to be lost if
-    /// too much is given to the depositor.
-    pub fn check_pool_value_from_withdraw(
-        lp_token_amount: u128,
-        lp_token_supply: u128,
-        swap_token_0_amount: u128,
-        swap_token_1_amount: u128,
-    ) {
-        let withdraw_result = CurveCalculator::lp_tokens_to_trading_tokens(
-            lp_token_amount,
-            lp_token_supply,
-            swap_token_0_amount,
-            swap_token_1_amount,
-            RoundDirection::Floor,
-        )
-        .unwrap();
-        let new_swap_token_0_amount = swap_token_0_amount - withdraw_result.token_0_amount;
-        let new_swap_token_1_amount = swap_token_1_amount - withdraw_result.token_1_amount;
-        let new_pool_token_supply = lp_token_supply - lp_token_amount;
-
-        let value = normalized_value(swap_token_0_amount, swap_token_1_amount).unwrap();
-        // since we can get rounding issues on the pool value which make it seem that
-        // the value per token has gone down, we bump it up by an epsilon of 1
-        // to cover all cases
-        let new_value = normalized_value(new_swap_token_0_amount, new_swap_token_1_amount).unwrap();
-
-        // the following inequality must hold:
-        // new_pool_value / new_pool_token_supply >= pool_value / pool_token_supply
-        // which can also be written:
-        // new_pool_value * pool_token_supply >= pool_value * new_pool_token_supply
-
-        let lp_token_supply = PreciseNumber::new(lp_token_supply).unwrap();
-        let new_lp_token_supply = PreciseNumber::new(new_pool_token_supply).unwrap();
-        assert!(new_value
-            .checked_mul(&lp_token_supply)
-            .unwrap()
-            .greater_than_or_equal(&value.checked_mul(&new_lp_token_supply).unwrap()));
-    }
-
-    prop_compose! {
-        pub fn total_and_intermediate(max_value: u64)(total in 1..max_value)
-                        (intermediate in 1..total, total in Just(total))
-                        -> (u64, u64) {
-           (total, intermediate)
-       }
-    }
-}
```

```diff
--- upstream/programs/cp-swap/src/curve/constant_product.rs
+++ crate/src/curve/constant_product.rs
@@ -89,195 +89,3 @@
         })
     }
 }
-
-#[cfg(test)]
-mod tests {
-    use {
-        super::*,
-        crate::curve::calculator::{
-            test::{
-                check_curve_value_from_swap, check_pool_value_from_deposit,
-                check_pool_value_from_withdraw, total_and_intermediate,
-            },
-            RoundDirection, TradeDirection,
-        },
-        proptest::prelude::*,
-    };
-
-    fn check_pool_token_rate(
-        token_a: u128,
-        token_b: u128,
-        deposit: u128,
-        supply: u128,
-        expected_a: u128,
-        expected_b: u128,
-    ) {
-        let results = ConstantProductCurve::lp_tokens_to_trading_tokens(
-            deposit,
-            supply,
-            token_a,
-            token_b,
-            RoundDirection::Ceiling,
-        )
-        .unwrap();
-        assert_eq!(results.token_0_amount, expected_a);
-        assert_eq!(results.token_1_amount, expected_b);
-    }
-
-    #[test]
-    fn trading_token_conversion() {
-        check_pool_token_rate(2, 49, 5, 10, 1, 25);
-        check_pool_token_rate(100, 202, 5, 101, 5, 10);
-        check_pool_token_rate(5, 501, 2, 10, 1, 101);
-    }
-
-    #[test]
-    fn fail_trading_token_conversion() {
-        let results = ConstantProductCurve::lp_tokens_to_trading_tokens(
-            5,
-            10,
-            u128::MAX,
-            0,
-            RoundDirection::Floor,
-        );
-        assert!(results.is_none());
-        let results = ConstantProductCurve::lp_tokens_to_trading_tokens(
-            5,
-            10,
-            0,
-            u128::MAX,
-            RoundDirection::Floor,
-        );
-        assert!(results.is_none());
-    }
-
-    fn test_truncation(
-        source_amount: u128,
-        swap_source_amount: u128,
-        swap_destination_amount: u128,
-        expected_source_amount_swapped: u128,
-        expected_destination_amount_swapped: u128,
-    ) {
-        let invariant = swap_source_amount * swap_destination_amount;
-        let destination_amount_swapped = ConstantProductCurve::swap_base_input_without_fees(
-            source_amount,
-            swap_source_amount,
-            swap_destination_amount,
-        );
-        assert_eq!(source_amount, expected_source_amount_swapped);
-        assert_eq!(
-            destination_amount_swapped,
-            expected_destination_amount_swapped
-        );
-        let new_invariant = (swap_source_amount + source_amount)
-            * (swap_destination_amount - destination_amount_swapped);
-        assert!(new_invariant >= invariant);
-    }
-
-    #[test]
-    fn constant_product_swap_rounding() {
-        let tests: &[(u128, u128, u128, u128, u128)] = &[
-            // spot: 10 * 70b / ~4m = 174,999.99
-            (10, 4_000_000, 70_000_000_000, 10, 174_999),
-            // spot: 20 * 1 / 3.000 = 6.6667 (source can be 18 to get 6 dest.)
-            (20, 30_000 - 20, 10_000, 20, 6),
-            // spot: 19 * 1 / 2.999 = 6.3334 (source can be 18 to get 6 dest.)
-            (19, 30_000 - 20, 10_000, 19, 6),
-            // spot: 18 * 1 / 2.999 = 6.0001
-            (18, 30_000 - 20, 10_000, 18, 6),
-            // spot: 10 * 3 / 2.0010 = 14.99
-            (10, 20_000, 30_000, 10, 14),
-            // spot: 10 * 3 / 2.0001 = 14.999
-            (10, 20_000 - 9, 30_000, 10, 14),
-            // spot: 10 * 3 / 2.0000 = 15
-            (10, 20_000 - 10, 30_000, 10, 15),
-            // spot: 100 * 3 / 6.001 = 49.99 (source can be 99 to get 49 dest.)
-            (100, 60_000, 30_000, 100, 49),
-            // spot: 99 * 3 / 6.001 = 49.49
-            (99, 60_000, 30_000, 99, 49),
-            // spot: 98 * 3 / 6.001 = 48.99 (source can be 97 to get 48 dest.)
-            (98, 60_000, 30_000, 98, 48),
-        ];
-        for (
-            source_amount,
-            swap_source_amount,
-            swap_destination_amount,
-            expected_source_amount,
-            expected_destination_amount,
-        ) in tests.iter()
-        {
-            test_truncation(
-                *source_amount,
-                *swap_source_amount,
-                *swap_destination_amount,
-                *expected_source_amount,
-                *expected_destination_amount,
-            );
-        }
-    }
-
-    proptest! {
-        #[test]
-        fn curve_value_does_not_decrease_from_swap(
-            source_token_amount in 1..u64::MAX,
-            swap_source_amount in 1..u64::MAX,
-            swap_destination_amount in 1..u64::MAX,
-        ) {
-            check_curve_value_from_swap(
-                source_token_amount as u128,
-                swap_source_amount as u128,
-                swap_destination_amount as u128,
-                TradeDirection::ZeroForOne
-            );
-        }
-    }
-
-    proptest! {
-        #[test]
-        fn curve_value_does_not_decrease_from_deposit(
-            pool_token_amount in 1..u64::MAX,
-            pool_token_supply in 1..u64::MAX,
-            swap_token_a_amount in 1..u64::MAX,
-            swap_token_b_amount in 1..u64::MAX,
-        ) {
-            let pool_token_amount = pool_token_amount as u128;
-            let pool_token_supply = pool_token_supply as u128;
-            let swap_token_a_amount = swap_token_a_amount as u128;
-            let swap_token_b_amount = swap_token_b_amount as u128;
-            // Make sure we will get at least one trading token out for each
-            // side, otherwise the calculation fails
-            prop_assume!(pool_token_amount * swap_token_a_amount / pool_token_supply >= 1);
-            prop_assume!(pool_token_amount * swap_token_b_amount / pool_token_supply >= 1);
-            check_pool_value_from_deposit(
-                pool_token_amount,
-                pool_token_supply,
-                swap_token_a_amount,
-                swap_token_b_amount,
-            );
-        }
-    }
-
-    proptest! {
-        #[test]
-        fn curve_value_does_not_decrease_from_withdraw(
-            (pool_token_supply, pool_token_amount) in total_and_intermediate(u64::MAX),
-            swap_token_a_amount in 1..u64::MAX,
-            swap_token_b_amount in 1..u64::MAX,
-        ) {
-            let pool_token_amount = pool_token_amount as u128;
-            let pool_token_supply = pool_token_supply as u128;
-            let swap_token_a_amount = swap_token_a_amount as u128;
-            let swap_token_b_amount = swap_token_b_amount as u128;
-            // Make sure we will get at least one trading token out for each
-            // side, otherwise the calculation fails
-            prop_assume!(pool_token_amount * swap_token_a_amount / pool_token_supply >= 1);
-            prop_assume!(pool_token_amount * swap_token_b_amount / pool_token_supply >= 1);
-            check_pool_value_from_withdraw(
-                pool_token_amount,
-                pool_token_supply,
-                swap_token_a_amount,
-                swap_token_b_amount,
-            );
-        }
-    }
-}
```

```diff
--- upstream/programs/cp-swap/src/utils/mod.rs
+++ crate/src/utils/mod.rs
@@ -1,7 +1,3 @@
-pub mod account_load;
 pub mod math;
-pub mod token;
 
-pub use account_load::*;
 pub use math::*;
-pub use token::*;
```

```diff
--- upstream/programs/cp-swap/src/utils/math.rs
+++ crate/src/utils/math.rs
@@ -1,15 +1,3 @@
-///! 128 and 256 bit numbers
-///! U128 is more efficient that u128
-///! https://github.com/solana-labs/solana/issues/19549
-use uint::construct_uint;
-construct_uint! {
-    pub struct U128(2);
-}
-
-construct_uint! {
-    pub struct U256(4);
-}
-
 pub trait CheckedCeilDiv: Sized {
     /// Perform ceiling division
     fn checked_ceil_div(&self, rhs: Self) -> Option<Self>;
@@ -25,17 +13,3 @@
         Some(quotient)
     }
 }
-
-pub trait DownCast {
-    fn to_u64(&self) -> Option<u64>;
-}
-
-impl DownCast for u128 {
-    fn to_u64(&self) -> Option<u64> {
-        if *self > u64::MAX as u128 {
-            None
-        } else {
-            Some(*self as u64)
-        }
-    }
-}
```
