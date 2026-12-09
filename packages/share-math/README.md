# @leansvm/share-math

Lean 4 specification and proofs for vault share conversion in the ERC-4626 style, with virtual assets and virtual shares (`vAssets`, `vShares`). It suits Solana vaults, staking pools, liquid staking tokens and lending reserves that mint shares against deposited tokens.

The library pins `leanprover/lean4:v4.36.0`, uses no Mathlib, and passes `lake build` and `#print axioms` (propext, Quot.sound, Classical.choice only). It contains no `sorry`, no custom `axiom` and no `native_decide`.

## Model

Write `VA = totalAssets + vAssets` and `VS = totalShares + vShares`. The share price is `VA / VS`.

| Operation | User gives | User gets | Rounding |
|---|---|---|---|
| `deposit` | `assets` | `floor(assets * VS / VA)` shares | down |
| `mint` | `ceil(shares * VA / VS)` assets | `shares` | up |
| `withdraw` | `ceil(assets * VS / VA)` shares | `assets` | up |
| `redeem` | `shares` | `floor(shares * VA / VS)` assets | down |

Every rounding favours the vault. `deposit` rejects any deposit that would mint 0 shares. `withdraw` and `redeem` reject requests above the vault's assets or share supply. A donation (a plain token transfer into the vault) raises `totalAssets` and is modelled as an operation anyone can perform.

## Theorems (17 public)

Counts come from `^theorem` declarations in `ShareMath/*.lean`; helpers are `private`. The test suite checks this list against the source.

`ShareMath.MulDiv`
1. `mulDivFloorChecked_sound`: if the checked floor returns `q`, then `d > 0`, `a * b < 2^128`, `q = floor(a * b / d)` and `q < 2^64`.
2. `mulDivCeilChecked_sound`: if the checked ceiling returns `q`, then `d > 0`, `a * b + (d - 1) < 2^128`, `q = ceil(a * b / d)` and `q < 2^64`.

`ShareMath.Conversion`

3. `deposit_then_redeem_no_profit`: redeeming the shares a deposit minted returns at most the deposit.
4. `mint_ceil_ge_deposit_assets`: the assets charged for minting `shares` would deposit back into at least `shares`.
5. `withdraw_burns_at_least_redeem_shares`: the shares burned to withdraw `assets` redeem for at least `assets`.
6. `zero_share_deposit_rejected`: if `previewDeposit` is 0, `deposit` returns `none`.
7. `deposit_share_price_nondecreasing`: `VA * VS' <= VA' * VS` after a deposit.
8. `mint_share_price_nondecreasing`: the same for mint.
9. `withdraw_share_price_nondecreasing`: the same for withdraw.
10. `redeem_share_price_nondecreasing`: the same for redeem.
11. `deposit_loss_lt_one_share`: `assets * VS - shares * VA < VA`, so a depositor loses less than the price of one share to rounding.

`ShareMath.Traces`

12. `trace_preserves_share_price`: over any list of deposits, mints, withdrawals, redemptions and donations, the final price is at least the initial price.
13. `trace_preserves_ratio_invariant`: every state reachable from an empty vault satisfies `totalShares * vAssets <= totalAssets * vShares`.
14. `redeem_le_total_assets_reachable`: in any reachable state, redeeming at most the share supply quotes a payout no larger than `totalAssets`.

`ShareMath.Inflation`

15. `first_depositor_attack_no_profit`: from an empty vault with `vAssets = 1`, `vShares = offset >= 1`, the attacker deposits `a0`, donates `d`, one victim deposits any amount (accepted with any share count, or rejected), and the attacker redeems all its shares. The payout is at most `a0 + d`.
16. `multi_victim_zero_share_rejected_no_profit`: any number of victim deposits that would each mint 0 shares are rejected and leave the vault unchanged.
17. `zero_offset_inflation_attack_witness`: a witness in an externally bootstrapped classic-vault model (no virtual offsets). The theorem starts from the assumed state `⟨1, 1, 0, 0⟩`, which a classic vault reaches by minting a first deposit of 1 asset 1:1 through a bootstrap rule this library does not have (here `deposit (emptyVault 0 0) 1` returns `none`). From there a donation of 3 and a victim deposit of 7 (which mints 1 share) let the attacker redeem 5 for a cost of 4, even with zero-share rejection.

`ShareMath/Inflation.lean` also has two `example`s with exact values: Astra's sequence against this vault (every victim rejected, attacker redeems 2 for a cost of 4) and the multi-victim limit below.

## Inflation attacks: what is and is not proven

Astra's counterexample against the floor formula without zero-share rejection, `vAssets = vShares = 1`: the attacker deposits 1 and donates 3, six victims each deposit 1 and receive 0 shares, and the attacker redeems its share for 5 after paying 4. With zero-share rejection all six deposits fail (theorem 16), and the `allow_zero_share_deposit` mutation shows the kernel rejecting the no-profit claim once the check is removed. The test suite runs the same sequence through both formulas.

A general no-profit theorem for many victims is false, so it is not claimed. Each victim who receives at least 1 share loses less than one share's price (theorem 11), and an attacker who holds most of the supply collects most of that loss. Exact counterexample with `offset = 1`: the attacker deposits 2 and donates 1 (cost 3), victims deposit 2, 2, 3 and 3 and each receive 1 share, and the attacker's 2 shares redeem for 4. A brute-force search during this build found profitable sequences of this kind at offset 1000 too, once the donation is about 5 x 10^8 and 2,002 victims each deposit just under twice the share price. A larger offset raises the donation the attack needs, and at the sizes searched the attack stayed possible.

Vaults that accept deposits from many users should therefore also give depositors a minimum-shares (slippage) parameter. The Anchor wrapper in `anchor/` does this on every handler; no theorem covers it.

## Proven and trusted

Proven by the Lean 4 kernel: the 17 theorems above about the `Nat` definitions in `ShareMath`, and the rejection of all 5 mutation files.

Trusted:
- That your on-chain program computes the same values as `ShareMath`. `rust-core/` is a reference implementation linked to the Lean model only by tests until it is checked with `lean-solana prove`. Its `cargo test` reads `test/vectors.txt`, which Lean generates with `#eval` (the JS suite regenerates it and fails if it drifts): 888 `u64` input vectors including zero denominators and `u64`/`u128` overflow edges. Previews must match Lean exactly; a state change must match Lean, or return `MathOverflow` where Lean's value does not fit `u64`.
- The JS mirror in `src/index.mjs`. It is compared with the same vectors and with Lean `#eval` output on 144 further vectors that go past `u64`. Every public function rejects negative or non-BigInt input.
- The Anchor wrapper in `anchor/`. Its handlers only call `rust-core` and check slippage; its tests run the handler bodies, not a Solana runtime.
- Token transfers, account validation, signer checks and CPI. The model covers share accounting only.
- Overflow outside `rust-core`. The Lean model uses unbounded `Nat`; `rust-core` rejects on overflow, so it can refuse more operations than the model but never returns a different value.

## Mutations

Each file is self-contained: it holds a hand-written copy of the definitions and proofs, not the production `ShareMath` module, so a rejection shows the theorem statements bite on the copy, and nothing checks that the copy matches production. Each file differs from a compiling baseline only between `-- MUTATION BEGIN` and `-- MUTATION END`; the baseline text for that block is `safeBlock` in `SHARE_MATH_MUTATIONS`. For each file `npm test` first restores the baseline block and requires `lean` to exit 0 with the same invocation (a positive control that also catches a missing toolchain), then requires the mutated file to fail with every error located inside the named theorem.

| File | Bug | Rejected theorem |
|---|---|---|
| `mutations/deposit_rounds_up.lean` | `previewDeposit` uses ceiling | `deposit_then_redeem_no_profit` |
| `mutations/withdraw_rounds_down.lean` | `previewWithdraw` uses floor | `withdraw_share_price_nondecreasing` |
| `mutations/redeem_rounds_up.lean` | `previewRedeem` uses ceiling | `redeem_share_price_nondecreasing` |
| `mutations/zero_offset_inflation.lean` | virtual offsets set to 0 (the classic bootstrap branch, dormant in the baseline, then mints the first deposit 1:1) | `first_depositor_attack_no_profit` |
| `mutations/allow_zero_share_deposit.lean` | zero-share check removed | `zero_share_deposit_rejected` and Astra's sequence |

## Rust core

`rust-core/` is a zero-dependency crate (`share-math-core`) with `mul_div_floor`, `mul_div_ceil`, `preview_*`, `deposit`, `mint`, `withdraw` and `redeem`. Inputs are `u64`, products are checked `u128`, results are narrowed to `u64`, and errors are `MathOverflow`, `ZeroShares`, `InsufficientAssets` and `InsufficientShares`. Functions carry `// @lean-theorem` annotations; the tests check that every annotation names a real theorem.

## Anchor wrapper

`anchor/` is a reference Anchor program (`share_vault`, `anchor-lang = "=0.31.1"`, program ID `FvmtyJeFRBjYdQLLLPjCs2VTFQ1pEQySF1UToRF26CyG`, a placeholder with no deployment). Each handler calls the matching `share_math_core` function and adds a user slippage bound: `min_shares` on deposit, `max_assets` on mint, `max_shares` on withdraw, `min_assets` on redeem. It keeps share accounting only; token transfer CPIs and per-user share balances are left to the integrating program. The crate type is `lib` because Charon cannot link `cdylib` (see `docs/plan/tools-wave-1/SPIKE-PROVE.md`); add `cdylib` to deploy. `cargo test` in `anchor/` runs 8 wrapper tests on Windows natively, one of which passes hand-built `AccountInfo`s through the derived `Operate::try_accounts` to check that the initialized authority satisfies `has_one` (the approach anchor-lang uses in its own unit tests).

## Incident basis

- SPL token-lending rounding bug: reported on GitHub in June 2021, tested by Neodyme on a chain copy on 1 Dec 2021 with an estimated theoretical drain of up to about $27M per hour across Tulip, Solend and Larix; patched with no reported exploitation. Source: The Block, 4 Dec 2021, https://www.theblock.co/amp/post/126318/solana-library-bug-could-have-seen-attackers-stealing-27-million-an-hour
- OtterSec, vault share inflation and rounding (18 Jan 2024): https://osec.io/blog/rounding-bugs
- OtterSec, SPL stable swap rounding (26 Apr 2022): https://osec.io/blog/spl-swap-rounding
- Jupiter Lend Liquidity and Lending assessment by Offside Labs (audit 10 to 18 Jul 2025, report dated Aug 2025), section 4.5 "Precision Loss and Inflation Attack", Medium, Partially Fixed, PDF page 11. Published at https://dev.jup.ag/assets/files/lend-liquidity-offside-e7263e513a28a25f7430215e7fb987fb.pdf#page=11 ; on 3 Dec 2026 that URL redirected to a 404, and the same report is at https://github.com/jup-ag/docs/blob/main/static/files/audits/lend-liquidity-offside.pdf

## Use

```sh
lake build                 # Lean library
npm test                   # static checks, axioms, mutations, vectors, Rust, Anchor
cd rust-core && cargo test
cd anchor && cargo test
UPDATE_VECTORS=1 npm test  # regenerate test/vectors.txt from Lean
```

```js
import { emptyVault, deposit, redeem } from "@leansvm/share-math";
const v = emptyVault(1n, 1000n);
const { vault, shares } = deposit(v, 1_000_000n);
```
