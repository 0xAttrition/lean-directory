/-!
# ShareMath.StakePool

The pool-token maths of the SPL Stake Pool program (the program behind JitoSOL and most Solana
liquid-staking pools), stated as plain arithmetic on natural numbers. Pinned to
solana-program/stake-pool at commit `26ca9dd11d4d562703b52383cd18881b37454e69`,
`program/src/state.rs` (`Fee::apply` and the `StakePool::calc_*` helpers).

https://github.com/solana-program/stake-pool/tree/26ca9dd11d4d562703b52383cd18881b37454e69

Each definition gives the exact `Option` result of the Rust function for `u64` inputs: the value
by floor or ceiling division, and `none` exactly where the Rust returns `None` (a result above
`u64::MAX`, a `u128` overflow, or a zero divisor). These are definitions only; the refinement
theorems live in `packages/prove/lean/ProveLib/StakePool.lean`.
-/

namespace ShareMath.StakePool

def U64_MAX : Nat := 2 ^ 64 - 1
def U128_MAX : Nat := 2 ^ 128 - 1

/-- The `u64::try_from` range check: the value when it fits in `u64`, `none` otherwise. -/
def toU64 (x : Nat) : Option Nat := if x ≤ U64_MAX then some x else none

/-- `⌈a / d⌉`: the floor quotient, plus one when the division leaves a remainder. -/
def ceilDiv (a d : Nat) : Nat := a / d + if a % d = 0 then 0 else 1

/-- `Fee::apply`: the fee on `amt` at rate `num / den`, rounded up; `0` when `den = 0`.
The `u128` arithmetic cannot overflow for `u64` inputs, so it never fails. -/
def feeApply (num den amt : Nat) : Nat := if den = 0 then 0 else ceilDiv (amt * num) den

/-- `calc_pool_tokens_for_deposit`: pool tokens minted for `lamports` at the pool's price,
`⌊lamports * supply / total⌋`, or `lamports` one-for-one while the pool is empty. -/
def poolTokensForDeposit (total supply lamports : Nat) : Option Nat :=
  if total = 0 ∨ supply = 0 then some lamports else toU64 (lamports * supply / total)

/-- `calc_lamports_withdraw_amount`: lamports paid for `tokens`, `⌊tokens * total / supply⌋`;
`0` when there is no supply. -/
def lamportsWithdrawAmount (total supply tokens : Nat) : Option Nat :=
  if supply = 0 then some 0 else toU64 (tokens * total / supply)

/-- `calc_pool_tokens_{stake,sol}_referral_fee`: the referrer's `pct` percent of a deposit fee,
rounded down. -/
def referralFee (pct fee : Nat) : Option Nat := toU64 (fee * pct / 100)

/-- `calc_pool_tokens_{stake,sol}_{deposit,withdrawal}_fee`: `Fee::apply`, range-checked to `u64`. -/
def poolTokensFee (num den amt : Nat) : Option Nat := toU64 (feeApply num den amt)

/-- `calc_epoch_fee_amount`: pool tokens minted to the manager so that they own `fee / (total + reward)`
of the pool after the reward, where `fee = feeApply num den reward`. With `T = total + reward` the
new tokens `n` satisfy `n / (supply + n) = fee / T`, so `n = ⌊supply * fee / (T - fee)⌋`.
`0` for no reward; `reward` itself when the fee is the whole pool or there is no supply; `none` when
the fee exceeds the pool, `supply * fee` overflows `u128`, or the result does not fit `u64`. -/
def epochFeeAmount (total supply num den reward : Nat) : Option Nat :=
  let fee := feeApply num den reward
  if reward = 0 then some 0
  else if total + reward = fee ∨ supply = 0 then some reward
  else if total + reward < fee ∨ U128_MAX < supply * fee then none
  else toU64 (supply * fee / (total + reward - fee))

/-- `get_lamports_per_pool_token`: lamports per pool token rounded up, `⌈total / supply⌉`;
`none` when there is no supply or `total + supply` overflows `u64`. -/
def lamportsPerPoolToken (total supply : Nat) : Option Nat :=
  if supply = 0 ∨ U64_MAX < total + supply then none else some (ceilDiv total supply)

end ShareMath.StakePool
