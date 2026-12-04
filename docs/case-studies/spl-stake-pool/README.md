# The pool-token maths of SPL Stake Pool, checked against a Lean spec

This is independent work by Lean Directory. It was not requested or reviewed by the maintainers of the SPL Stake Pool program, and it is not an audit. It proves the source at one commit. The deployed program was not checked against this commit: the program at `SPoo1Ku8WFXoNDMHPsrGSTSG1Y47rzgn41SLUNakuHy` (which owns the JitoSOL pool `Jito4APyf642JPZPx3hGc6WWJ8zPKtRbRs4P815Awbb`) has no verified build, so nothing here links its bytecode to this source.

`lean-solana prove` translated eleven functions from [solana-program/stake-pool](https://github.com/solana-program/stake-pool) at commit `26ca9dd11d4d562703b52383cd18881b37454e69` (`program/src/state.rs`) into Lean with Charon and Aeneas, and the Lean kernel checked one theorem per function against the spec in `packages/share-math/ShareMath/StakePool.lean`. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`.

## What was proven

Each function returns without panicking for every input, and its `Option` result is exactly the one below. `u64::MAX` is `2^64 - 1`; `⌈a / d⌉` is the floor quotient plus one when the division leaves a remainder.

1. `Fee::apply(&self, amt: u64) -> Option<u128>` always returns `Some`: `0` when `denominator = 0`, otherwise `⌈amt * numerator / denominator⌉` (`feeApply`). Its `u128` arithmetic cannot overflow for `u64` inputs, so it never returns `None`.
2. `calc_pool_tokens_for_deposit(lamports)` returns `Some(lamports)` when `total_lamports = 0` or `pool_token_supply = 0`. Otherwise it returns `floor(lamports * pool_token_supply / total_lamports)` when that fits in `u64`, and `None` when it does not (`poolTokensForDeposit`).
3. `calc_lamports_withdraw_amount(pool_tokens)` returns `Some(0)` when `pool_token_supply = 0`. Otherwise it returns `floor(pool_tokens * total_lamports / pool_token_supply)` when that fits in `u64`, and `None` when it does not (`lamportsWithdrawAmount`).
4. `calc_pool_tokens_stake_referral_fee(fee)` and `calc_pool_tokens_sol_referral_fee(fee)` return `floor(fee * pct / 100)` with `pct` the pool's `stake_referral_fee` or `sol_referral_fee` field, or `None` when that does not fit in `u64` (`referralFee`).
5. `calc_pool_tokens_{stake,sol}_{deposit,withdrawal}_fee(amount)` (four functions) return `Fee::apply` at the matching fee field, or `None` when that does not fit in `u64` (`poolTokensFee`).
6. `calc_epoch_fee_amount(reward)`, with `fee = feeApply(epoch_fee, reward)` and `T = total_lamports + reward`, returns `Some(0)` when `reward = 0`; `Some(reward)` when `T = fee` or `pool_token_supply = 0`; `None` when `fee > T` or `pool_token_supply * fee > u128::MAX`; otherwise `floor(pool_token_supply * fee / (T - fee))` when that fits in `u64`, and `None` when it does not (`epochFeeAmount`). That quotient is the number of new tokens `n` that gives the manager `fee / T` of the pool: `n / (supply + n) = fee / T`.
7. `get_lamports_per_pool_token()` returns `None` when `pool_token_supply = 0` or `total_lamports + pool_token_supply > u64::MAX`, and `⌈total_lamports / pool_token_supply⌉` otherwise (`lamportsPerPoolToken`).

The spec states each result as arithmetic on natural numbers (floor or ceiling division and the `u64` range check), not as a copy of the Rust steps. For example, the spec for `calc_lamports_withdraw_amount` has no `numerator < denominator` branch: the floor quotient is already `0` there, and the proof shows the two agree.

## Exact statements

From `packages/prove/lean/ProveLib/StakePool.lean`. `f args ⦃ r => P r ⦄` is Aeneas's total-correctness triple: the translated function returns normally (no panic) and its result satisfies `P`. `Option.map (fun x => x.val) o` is the result as a natural number.

```lean
∀ fee amt, Fee.apply fee amt ⦃ o => Option.map (fun x => x.val) o =
  some (feeApply fee.numerator.val fee.denominator.val amt.val) ⦄

∀ p x, calc_pool_tokens_for_deposit p x ⦃ o => Option.map (fun x => x.val) o =
  poolTokensForDeposit p.total_lamports.val p.pool_token_supply.val x.val ⦄

∀ p x, calc_lamports_withdraw_amount p x ⦃ o => Option.map (fun x => x.val) o =
  lamportsWithdrawAmount p.total_lamports.val p.pool_token_supply.val x.val ⦄

∀ p x, calc_pool_tokens_stake_referral_fee p x ⦃ o => Option.map (fun x => x.val) o =
  referralFee p.stake_referral_fee.val x.val ⦄            -- and sol_referral_fee

∀ p x, calc_pool_tokens_stake_deposit_fee p x ⦃ o => Option.map (fun x => x.val) o =
  poolTokensFee p.stake_deposit_fee.numerator.val p.stake_deposit_fee.denominator.val x.val ⦄
                                                          -- and the other three fee fields

∀ p x, calc_epoch_fee_amount p x ⦃ o => Option.map (fun x => x.val) o =
  epochFeeAmount p.total_lamports.val p.pool_token_supply.val
    p.epoch_fee.numerator.val p.epoch_fee.denominator.val x.val ⦄

∀ p, get_lamports_per_pool_token p ⦃ o => Option.map (fun x => x.val) o =
  lamportsPerPoolToken p.total_lamports.val p.pool_token_supply.val ⦄
```

The run's statement audit compares each proved theorem with these macros, so a proof cannot weaken them.

## What is trusted

- Charon's and Aeneas's translation of the Rust into Lean, Aeneas's Lean models of `u64`/`u128` arithmetic and casts, and the four models `prove` supplies for `u64::try_from(u128)`, the `?` operator on `Option`, and `Result::ok` (named in the receipt's `trusted` field).
- The spec definitions in `packages/share-math/ShareMath/StakePool.lean`. They are short; read them.
- That `crate/` holds the upstream bytes. `UPSTREAM.json` records the upstream git blob id and the kept line ranges; `EXTRACTION.md` has the `diff -u`. The crate keeps every method body byte-identical and reduces the `StakePool` struct to the nine fields the methods read. A unit test checks the LICENSE blob id offline, and a live test refetches the upstream file, checks its blob id and rebuilds the excerpt from the kept ranges.
- That the program's callers pass the fields these functions read. How the program sets those fields (fee validation, referral bounds) is not part of the proof; see [Not covered](#not-covered).
- The prove image. `receipt.json` comes from the Docker runner in CI, and its `toolchains.images` field records the image digest. See [Receipt](#receipt).

## Not covered

- Everything in `state.rs` outside `crate/`, including `Fee::check_withdrawal`, the account checks and `update_fee`, and all of `processor.rs` (the instructions that call these functions and the fee validation in `process_initialize` and `process_set_fee`).
- The deployed program at `SPoo1Ku8WFXoNDMHPsrGSTSG1Y47rzgn41SLUNakuHy`. It has no verified build, so there is no link from its bytecode to this commit.
- Properties that need caller invariants, such as "a fee never exceeds the amount" (true when `numerator <= denominator`, which the program checks on every fee write but this proof does not see).

## How to reproduce

From the repository root, with the prove toolchain ready (`lean-solana prove doctor`):

```sh
node packages/prove/bin/prove.mjs docs/case-studies/spl-stake-pool/crate --spec stake-pool --json
```

It prints the receipt. `ok` is `true` and each of the eleven obligations has `status: "proven"`. Set `LEANSVM_PROVE_RUNNER=docker` to run in two `--network none` containers, as CI does. `verification.sourceSha256` covers every file in `crate/` except `target/`, so a `Cargo.lock` left by a manual `cargo check` changes it; delete the lock file before comparing with `receipt.json`.

The tests in `packages/prove/test/prove.test.mjs`:

```sh
node --test packages/prove/test/prove.test.mjs
LEANSVM_PROVE_LIVE=1 node --test --test-concurrency=1 packages/prove/test/prove.test.mjs
```

The live run proves this crate, checks that thirteen deliberately broken versions of the functions (`packages/prove/test/fixtures/stake_pool_mutants.rs`) each fail on a Lean goal, runs that file's Rust test showing each broken version returns a different result from upstream on a concrete input, and refetches the upstream file to compare bytes.

## Receipt

`receipt.json` is the unedited receipt from the Docker runner in CI (`runner: "docker"`), the `prove-receipt-spl-stake-pool.json` artifact of `.github/workflows/prove.yml` at commit 355322b. An earlier WSL run on a laptop gave the same `sourceSha256`, obligations and axioms.

## Licence

`crate/src/state.rs` is copied from solana-program/stake-pool under the Apache License 2.0 (`LICENSE`). `NOTICE` lists the changes.
