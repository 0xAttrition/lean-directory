# @leansvm/amm-math

Lean 4 proofs about constant-product and concentrated-liquidity (CLMM) AMM arithmetic, with a zero-dependency BigInt mirror in JavaScript.

The library pins `leanprover/lean4:v4.36.0`, uses no Mathlib, and passes `lake build` and `#print axioms` with `propext`, `Quot.sound` and `Classical.choice` only.

## Reference implementation

`AmmMath.ConstantProduct` models one deployed program: Raydium CP-Swap (`CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C`) at commit [`3d69122790e97cd6aff24e8ba95940793773f58c`](https://github.com/raydium-io/raydium-cp-swap/tree/3d69122790e97cd6aff24e8ba95940793773f58c/programs/cp-swap/src). The functions follow `curve/constant_product.rs`, `curve/fees.rs`, `curve/calculator.rs` and the zero-amount checks in `instructions/deposit.rs` and `instructions/withdraw.rs`, with the same rounding at every step:

| Step | Source | Rounding |
|---|---|---|
| Trade fee on input | `Fees::trading_fee` | up |
| Exact-in output | `swap_base_input_without_fees` | down |
| Exact-out curve input | `swap_base_output_without_fees` | up |
| Exact-out fee gross-up | `Fees::calculate_pre_fee_amount` | up |
| Deposit charge per LP share | `lp_tokens_to_trading_tokens(.., Ceiling)` | up, except a floor of 0 stays 0 and the deposit is rejected |
| Withdraw payout per LP share | `lp_tokens_to_trading_tokens(.., Floor)` | down |

Fee rates are in millionths, as in Raydium's `FEE_RATE_DENOMINATOR_VALUE = 1_000_000`. A fee of `b` basis points is rate `b * 100`.

Modelling choices: the creator fee rate is 0; protocol and fund fees are carved out of the trade fee and do not change any modelled amount; reserves are the fee-excluded vault amounts (`vault_amount_without_fee`); Token-2022 transfer fees are outside these functions and are not modelled. Pool initialisation is not modelled.

## What is proven

All in `AmmMath/ConstantProduct.lean`, namespace `AmmMath.ConstantProduct`:

| Theorem | Statement in plain words |
|---|---|
| `swap_out_lt_reserve` | With non-empty reserves, an exact-in swap never pays out the whole output reserve. |
| `swap_out_rounds_down` | The fee kept is at least the real-valued fee, and the output is at most the real-valued curve output. |
| `swap_k_nondecreasing` | `x * y` never falls across an exact-in swap, measured on the same fee-excluded vault amounts Raydium compares in its own `constant_after >= constant_before` check. |
| `swap_roundtrip_no_free_value` | Swapping in and straight back never returns more than the original input. The reverse swap uses the real post-swap reserve, which keeps the LP fee (`x + amountIn` with protocol, fund and creator fees at 0), and any smaller reserve. |
| `swap_exact_out_input_rounds_up` | Exact-out input covers the real-valued curve input and the real-valued fee. |
| `swap_exact_out_k_nondecreasing` | `x * y` never falls across an exact-out swap. |
| `swap_exact_out_covers_target` | Paying the exact-out quote as an exact-in swap returns at least the requested output. |
| `lp_deposit_rounds_up` | A deposit charges at least the value of the LP shares it mints, in both tokens. |
| `lp_withdraw_rounds_down` | A withdrawal pays at most the value of the LP shares it burns, in both tokens. |
| `lp_deposit_share_value_nondecreasing` | Reserves per LP share never fall on a deposit. |
| `lp_withdraw_share_value_nondecreasing` | Reserves per LP share never fall on a withdrawal. |
| `lp_deposit_then_withdraw_no_profit` | Minting LP shares and burning them at once never returns more than was deposited. |
| `swap_out_checked_sound` | If the checked `u128` execution (`u64` in, `u64` out, `none` on any overflow, underflow or division by zero) returns a value, it equals the `Nat` spec. |
| `swap_out_checked_total` | With `u64` reserves and input, a fee rate up to 100% and a non-empty input vault, no checked step fails. |

On bit widths: Raydium subtracts the fee before multiplying, so the largest product is `amountInLessFee * y`, below `2^64 * 2^64 = 2^128`, and the fee product `amountIn * feeRate` stays below `2^84`. A Uniswap-V2-style numerator `amountIn * (denominator - fee) * y` would need about 148 bits with a millionths denominator; this program does not compute it, so the theorem bounds the products it does compute.

Each file in `mutations/` is the production module with exactly one line changed and a comment header naming the change and a counterexample. The tests first compile the reverted text (the production module) with the same `lake env lean` call as a positive control, then require the mutation to fail with an error inside the named theorem and no toolchain or import failure. `scripts/gen-mutations.mjs` regenerates the files after a production edit.

- `swap_rounds_up_out.lean`: exact-in output rounds up; `swap_out_rounds_down` fails (`x = y = 10`, input 1, fee 0 gives output 1 and `1 * 11 > 1 * 10`).
- `lp_mint_rounds_up.lean`: deposits charge the floor of the token-0 share; `lp_deposit_rounds_up` fails (`x = 2`, `y = 3`, supply 3, deposit 2 LP is charged 1 of token 0 and `2 * 2 > 1 * 3`).
- `clmm_step_rounds_wrong.lean`: a zero-for-one swap step rounds its token-1 output up; `swap_step_amount_out_rounds_down` fails (`pa = 1`, `pb = 2`, `L = 1` pays 1 and `1 * 2^64 > 1`).

## Concentrated liquidity (CLMM)

`AmmMath.SqrtPrice`, `AmmMath.ClmmStep` and `AmmMath.TickMath` model Raydium CLMM (`CAMMCzo5YL8w4VFF8KVHrK22GGUsp5VTaW7grrKgrWqK`) at commit [`6d7a0f82d2f293c553c69aaf943377367c6c4cc6`](https://github.com/raydium-io/raydium-clmm/tree/6d7a0f82d2f293c553c69aaf943377367c6c4cc6/programs/amm/src/libraries): `liquidity_math.rs` (`get_delta_amount_0_unsigned`, `get_delta_amount_1_unsigned`, `get_delta_amounts_for_swap`), `sqrt_price_math.rs` (`get_next_sqrt_price_from_input`), `full_math.rs` and `tick_math.rs`. Prices are Q64.64 square roots. `MIN_TICK`, `MAX_TICK`, `MIN_SQRT_PRICE_X64`, `MAX_SQRT_PRICE_X64` and the 19 tick factors are copied verbatim from the pinned `tick_math.rs`, and a test checks the Lean and JS copies agree.

| Theorem | Statement in plain words |
|---|---|
| `amount0_delta_checked_exact` | With `u128` arguments, the checked token-0 amount returns `r` exactly when the lower price is non-zero, `r` is the `Nat` spec and `r` fits in `u64`. |
| `amount1_delta_checked_exact` | The same for token 1, which has no zero-price check. |
| `add_then_remove_liquidity_no_profit` | Adding liquidity charges the ceiling and removing pays the floor, for both tokens. |
| `split_range_payout_le_unsplit` | Splitting a range at an interior price never pays out more than the unsplit range. |
| `swap_step_amount_in_rounds_up` | A step's input is at least the real-valued input between the two prices. |
| `swap_step_amount_out_rounds_down` | A step's output is at most the real-valued output between the two prices. |
| `swap_step_next_sqrt_price_favors_pool` | The next price after an input rounds toward the current price in both directions. |
| `swap_step_input_within_budget` | The input recomputed between the current price and the rounded next price is at most the input given. |
| `sqrt_price_at_extreme_ticks` | `MIN_TICK`, 0 and `MAX_TICK` give `MIN_SQRT_PRICE_X64`, `2^64` and `MAX_SQRT_PRICE_X64`. |
| `sqrt_price_at_tick_well_defined` | For every tick the ratio is in `(0, 2^64]`, so the positive-tick `u128::MAX / ratio` never divides by zero and fits in `u128`; non-positive ticks give at most `2^64` and positive ticks at least `2^64 - 1`. |
| `tick_factor_steps_monotone` | Each factor step `r -> (r * c) >> 64` is monotone in `r` and never increases it. |

Tick monotonicity is proven per step only. Lean does not prove that a larger tick gives a larger sqrt price for the whole function. The test suite checks that claim exhaustively in JavaScript instead: all 887,273 ticks give strictly increasing prices and round-trip through a BigInt port of `get_tick_at_sqrt_price`, mirroring the pinned Rust tests.

That sweep checks the port against itself, so the expected values come from Raydium's own code. `scripts/tick-oracle/tick_math_6d7a0f82.rs` is lines 11 to 192 of the pinned `tick_math.rs`, copied byte for byte; `scripts/tick-oracle/main.rs` supplies std-only stand-ins for `uint`'s `U128`, `require!` and `Result`, and writes `test/fixtures/tick-oracle.json` (9,259 ticks: every 97th tick, every `±2^k` and its neighbours, and both extremes and their neighbours, each with `get_tick_at_sqrt_price` of the price and of the price minus 1). The JS port must match every row. The Lean `sqrtPriceAtTick` must match 296 of them, the `±2^k`, neighbour and extreme rows plus every 50th row, checked with `#guard` in one `lake env lean --stdin` call. A JS mutation that changes the bit-0 factor from `...b800` to `...b801` passes the sweep and fails the fixture, and a test keeps it that way. Regenerate the fixture with `rustc -O --edition 2021 scripts/tick-oracle/main.rs -o <tmp>/tick-oracle` and `<tmp>/tick-oracle > test/fixtures/tick-oracle.json`; no crates are fetched. The npm package ships the generator but not `test/`; the fixture and tests live in the source repository.

On bit widths: the plan for this ticket expected a `2^256` bound on `L * (pb - pa) * 2^64`. Raydium's `full_math.rs` widens to 512 bits when 256 would overflow, so no such failure exists; the only failures are a zero lower price and a result above `u64::MAX`, and the checked theorems state exactly that. For `u64` inputs the token-0 branch of `get_next_sqrt_price_from_input` always takes its first `U256` path, which is the one modelled.

Not modelled: `compute_swap`'s fee arithmetic and its choice between reaching the target price and stopping short, tick crossing, tick arrays, fee growth and rewards. These are the rounding primitives that `compute_swap` calls.

## What is trusted

- The on-chain program is not proven. These theorems are about the maths in the Lean model. Its match with Raydium's Rust source is by manual reading of the pinned commit and by the test vectors below, not by a machine-checked link.
- The JS mirrors in `src/constant-product.mjs` and `src/clmm.mjs` are tested against the theorems on sampled inputs and against reference vectors. They are not themselves proven.
- Whole-function tick monotonicity rests on the exhaustive JS sweep, not on a Lean proof.
- Price discovery, MEV, oracle use, account validation and token transfer logic are out of scope.

## Tests

`node --test packages/amm-math/test/constant-product.test.mjs` runs:

- the 10 swap vectors from `constant_product_swap_rounding` and the 3 LP vectors from `trading_token_conversion` in the pinned `constant_product.rs`;
- fee vectors worked by hand from the pinned formulas, since the pinned tests have no numeric vectors with a non-zero fee;
- every theorem as an executable check on sampled `u64` inputs;
- input validation: every exported function throws on non-BigInt, negative or out-of-range values, since those cannot occur in Lean's `Nat` or the program's unsigned integers;
- `lake build`, `#print axioms` on every public theorem, a scan for `sorry`, `admit`, `axiom` and `native_decide`, the mutation checks above, and the manifest against `registry/tool.schema.json`.

`node --test packages/amm-math/test/amm-math.test.mjs` runs the CLMM checks: the exhaustive tick sweep, the `tick_round_down` vectors from the pinned `tick_math.rs`, every CLMM theorem on sampled inputs, input validation, theorem-list parity for each module, `#print axioms` over all four modules and the CLMM mutation.

## Incident basis

- SPL token-lending rounding bug: reported June 2021, Neodyme had a working proof-of-concept against a local copy of Solend at 13:00 CET on 2 December 2021 and estimated a theoretical drain of about $27M per hour; Solend, Tulip and Larix were patched by 3 December with no reported exploitation ([Neodyme disclosure timeline](https://neodyme.io/en/blog/lending_disclosure/); [The Block, 4 Dec 2021](https://www.theblock.co/amp/post/126318/solana-library-bug-could-have-seen-attackers-stealing-27-million-an-hour)). That bug class, share conversion rounding in the user's favour, is what the LP rounding theorems rule out for this model.
- OtterSec rounding analyses: [SPL stable swap rounding](https://osec.io/blog/spl-swap-rounding) (26 Apr 2022) and [vault share rounding](https://osec.io/blog/rounding-bugs) (18 Jan 2024).
- Crema Finance (July 2022, $8.8M gross) was a missing owner check on a spoofed tick account in a concentrated-liquidity program. That is an account validation bug. Neither the constant-product nor the CLMM maths here addresses it, since both assume the tick and price inputs come from validated accounts.

## JavaScript

```js
import { swapOut, swapInExactOut, deposit, withdraw } from "@leansvm/amm-math";

swapOut(1_000_000n, 1_000_000n, 10_000n, 2_500n); // 9876n
swapInExactOut(1_000_000n, 1_000_000n, 9_876n, 2_500n); // 10000n
```
