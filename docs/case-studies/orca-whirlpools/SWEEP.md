# Orca Whirlpools math: no-panic sweep

## Re-run on the 0.5.2 prover (6 Dec 2026): 30 of 56 proven

Same 56 functions, same Whirlpools commit, prover commit 050ee6c (loop unrolling over fixed-size word loops, and proofs of callees reused at call sites). The run's receipts are kept, one per function, under `studies/orca-whirlpools/receipts/2026-12-06-050ee6c/`, and the public study page is built from them. Every proven function rests on `propext`, `Quot.sound` and `Classical.choice` only.

Up from 11. Nothing proven on 5 Dec was lost. Newly proven (19):

- bit_math: `checked_mul_div_round_up`, `checked_mul_div_round_up_if`, `div_round_up`, `div_round_up_if`.
- token_math: `get_next_sqrt_price_from_b_round_down`.
- u256_math: `mul_u256`, and on `U256Muldiv`: `add`, `sub`, `eq`, `lt`, `gt`, `lte`, `gte`, `is_zero`, `num_words`, `shift_word_left`, `shift_word_right`, `get_add_inverse`, `try_into_u128`.

The six functions that do panic on some input (below) still come back not proven, as they should; the study build refuses a run where one of them is proven. The remaining 20 not proven are the callee chains into `div`, `mul` and the swap and tick functions, the `> i128::MAX` cast guard and the long constant chains, listed below.

The sweep ran while unrelated commits landed, so its receipts name nine checkout commits. `scripts/study-run.mjs --same-prover 050ee6c` checked with git that `packages/prove` and `packages/cli` are identical across all of them before crediting the run to one prover build.

## First run (5 Dec 2026): 11 of 56 proven

`lean-solana prove crate --spec no-panic=<fn>` (0.5.2 dev, commit bc973d3), one run per function, on the 56 non-test functions of
Whirlpools commit 0f478e7a5f `programs/whirlpool/src/math/` (extracted by `extract.mjs`). Aeneas translated the whole crate (about 3,600 lines) in about 5 s; each run took about 85 s.

Result: 11 proven, 45 not proven. Raw per-function JSON receipts are not kept in the repo; the list below is from the run log.

## Proven (returns on every input in the translated model)

bit_math: `checked_mul_div`, `checked_mul_shift_right`, `checked_mul_shift_right_round_up_if`.
token_math: `AmountDeltaU64::lte`, `AmountDeltaU64::exceeds_max`, `get_amount_delta_b`, `try_get_amount_delta_b`, `increasing_price_order`.
u256_math: `U256Muldiv::new`, `U256Muldiv::copy`, `hi_lo`.

## Not proven because the function does panic on some input (callers are expected to stay in range)

- `U256Muldiv::get_word`, `get_word_u128`, `update_word`: an index of 4 or more is out of bounds (stuck goal `↑x1 < 4`).
- `AmountDeltaU64::value`: panics on `ExceedsMax` by design (goal `False`).
- `tick_index_from_sqrt_price`: `128 - leading_zeros - 1` underflows for a sqrt price of 0 (goal `1 ≤ 128 - leading_zeros`). Whirlpool keeps sqrt prices inside [MIN_SQRT_PRICE, MAX_SQRT_PRICE], so this is a precondition, not a reachable bug.
- `div_loop`: an internal helper whose index arguments are unbounded when called directly.

## Not proven because the automatic proof script cannot do it yet

- Loops (16, all in u256_math: `add`, `sub`, `eq`, `lt`, `num_words`, the shifts, ...): the shared script has no loop invariants. The loops run over the 4 fixed words.
- Calls into functions the script does not finish (`compute_swap`, `get_amount_fixed_delta`, `get_amount_delta_a`, `get_next_sqrt_price*`, `U256Muldiv::div`, `mul`, ...): simp hits its recursion limit, and with a higher limit the script stops at the first call it has no step spec for.
- Nonlinear mask and shift bounds (`mul_u256`, `mul_shift_96`): `(x & 0xFFFF_FFFF_FFFF_FFFF) * (y >> 64) ≤ u128::MAX` holds, proven by hand with `Nat.and_le_right` and `Nat.mul_le_mul`.
- Round-up after division (`div_round_up*`, `checked_mul_div_round_up*`): the `+1` only happens when the remainder is nonzero, so the divisor is at least 2.
- `convert_to_liquidity_delta`: the `> i128::MAX` guard before negation is not connected to the cast.
- `sqrt_price_from_tick_index`, `get_sqrt_price_positive_tick`: heartbeat timeout on long constant chains.
