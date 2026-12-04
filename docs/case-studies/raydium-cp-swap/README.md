# Three functions from Raydium CP-Swap, checked against a Lean spec

This is independent work by Lean Directory. It was not requested or reviewed by Raydium, and it is not an audit. The deployed program was not checked against this commit.

`lean-solana prove` translated three leaf functions from [raydium-cp-swap](https://github.com/raydium-io/raydium-cp-swap) at commit `3d69122790e97cd6aff24e8ba95940793773f58c` into Lean with Charon and Aeneas, and the Lean kernel checked one theorem per function against the constant-product spec in `packages/amm-math/AmmMath/ConstantProduct.lean`. The theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`.

## What was proven

Each line below is the theorem's statement in words. The exact Lean statements follow in the next section.

1. `Fees::trading_fee(amount: u128, trade_fee_rate: u64) -> Option<u128>` returns without panicking for every input. It returns `Some(fee)` exactly when `amount * trade_fee_rate + 1_000_000 <= u128::MAX`, with `fee = ceil(amount * trade_fee_rate / 1_000_000)` (`tradeFee`), and `None` otherwise.
2. `ConstantProductCurve::swap_base_input_without_fees(input, input_vault, output_vault: u128) -> u128` returns without panicking and equals `floor(input * output_vault / (input_vault + input))` (`swapOut input_vault output_vault input 0`), for inputs where `input * output_vault <= u128::MAX`, `input_vault + input <= u128::MAX` and `input_vault + input > 0`. Outside this domain the function is not covered by this proof.
3. `ConstantProductCurve::lp_tokens_to_trading_tokens(lp, supply, vault_0, vault_1: u128, round_direction) -> Option<TradingTokenResult>` returns without panicking for every input. It returns `Some` exactly when `lp * vault_0 <= u128::MAX`, `lp * vault_1 <= u128::MAX` and `supply > 0`, and `None` otherwise. With `Floor` each amount is `floor(lp * vault / supply)` (`lpToTokensFloor`). With `Ceiling` each amount is that floor plus one when the division leaves a remainder and the floor is not zero (`lpToTokensCeil`).

`AmmMath.ConstantProduct` has related results about these definitions (the swap rounds down, `k` does not decrease, a round trip returns no more than was put in). Those need further caller assumptions and are not part of these three theorems.

## Exact statements

From `packages/prove/lean/ProveLib/AmmConstantProduct.lean`. `f args ⦃ r => P r ⦄` is Aeneas's total-correctness triple: the translated function returns normally (no panic) and its result satisfies `P`. `U128.max` is `2^128 - 1` and `FEE_DENOM` is `1_000_000`.

```lean
∀ amount rate, trading_fee amount rate ⦃ o => match o with
  | some fee => amount.val * rate.val + FEE_DENOM ≤ U128.max ∧ fee.val = tradeFee amount.val rate.val
  | none => U128.max < amount.val * rate.val + FEE_DENOM ⦄

∀ input x y, input.val * y.val ≤ U128.max → x.val + input.val ≤ U128.max → 0 < x.val + input.val →
  swap_base_input_without_fees input x y ⦃ out => out.val = swapOut x.val y.val input.val 0 ⦄

∀ lp supply v0 v1 dir, lp_tokens_to_trading_tokens lp supply v0 v1 dir ⦃ o => match o with
  | some r => lp.val * v0.val ≤ U128.max ∧ lp.val * v1.val ≤ U128.max ∧ 0 < supply.val ∧
      (match dir with
        | .Floor => r.token_0_amount.val = lpToTokensFloor lp.val supply.val v0.val ∧
            r.token_1_amount.val = lpToTokensFloor lp.val supply.val v1.val
        | .Ceiling => r.token_0_amount.val = lpToTokensCeil lp.val supply.val v0.val ∧
            r.token_1_amount.val = lpToTokensCeil lp.val supply.val v1.val)
  | none => U128.max < lp.val * v0.val ∨ U128.max < lp.val * v1.val ∨ supply.val = 0 ⦄
```

The run's statement audit compares each proved theorem with these macros, so a proof cannot weaken them.

## What is trusted

- Charon's and Aeneas's translation of the Rust into Lean, Aeneas's Lean models of `u128` arithmetic and `Option::unwrap`, and the two models `prove` supplies for the `?` operator on `Option` (named in the receipt's `trusted` field).
- The spec definitions in `packages/amm-math/AmmMath/ConstantProduct.lean` (`tradeFee`, `swapOut`, `lpToTokensFloor`, `lpToTokensCeil`). They are short; read them.
- For `swap_base_input_without_fees`, that callers stay inside the stated domain. That is checked by reading and is not proven.
- That `crate/` holds the upstream bytes. `UPSTREAM.json` records each file's upstream git blob id and the kept line ranges; `EXTRACTION.md` has the `diff -u` for each file. A unit test checks the blob ids of the unmodified files offline, and a live test refetches every upstream file and compares bytes.
- The committed `receipt.json` comes from the WSL runner (`runner: "local-unisolated"`), which runs translation and checking without container isolation. See [Receipt](#receipt).

## Not covered

- In `crate/`: `swap_base_output_without_fees`, `floor_div`, `protocol_fee`, `fund_fee`, `creator_fee`, `creator_fee_shared_amount`, `split_creator_fee`, `calculate_pre_fee_amount`, `CheckedCeilDiv::checked_ceil_div`.
- Everything in raydium-cp-swap outside `crate/`, including `CurveCalculator::swap_base_input` and the program's instructions.
- The deployed program at `CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C`. See [check_program record](#check_program-record).

## How to reproduce

From the repository root, with the prove toolchain ready (`lean-solana prove doctor`):

```sh
node packages/prove/bin/prove.mjs docs/case-studies/raydium-cp-swap/crate --spec amm-cp --json
```

It prints the receipt. `ok` is `true` and each of the three obligations has `status: "proven"`. Set `LEANSVM_PROVE_RUNNER=docker` to run in two `--network none` containers, as CI does. `verification.sourceSha256` covers every file in `crate/` except `target/`, so a `Cargo.lock` left by a manual `cargo check` changes it; delete the lock file before comparing with `receipt.json`.

The tests in `packages/prove/test/prove.test.mjs`:

```sh
node --test packages/prove/test/prove.test.mjs
LEANSVM_PROVE_LIVE=1 node --test --test-concurrency=1 packages/prove/test/prove.test.mjs
```

The live run proves this crate, checks that ten deliberately broken versions of the three functions (`packages/prove/test/fixtures/amm_cp_mutants.rs`) each fail, and refetches the upstream files to compare bytes.

To check the extraction by hand, download each upstream file at the commit, run `git hash-object <file>`, compare with `UPSTREAM.json`, and compare the `diff -u` output with `EXTRACTION.md`.

## Receipt

`receipt.json` is the receipt from a WSL run on a laptop (`runner: "local-unisolated"`). Its `note` key and the shortened `targetDir` were added by hand; every other field is the run's output. `.github/workflows/prove.yml` produces the same receipt with the Docker runner as `prove-receipt-raydium-cp-swap.json`, and that Docker receipt replaces this file once CI has run.

## check_program record

`check-program.json` is the response from a read-only `GET https://lean.directory/v1/programs/CPMMoo8L3F4NbTegBCKVNunggL7H1ZpdTHKxQB5qKP1C`, saved with indentation added and no other change (`checkedAt` gives the time). It reports `status: "unverified"` and no attestation: Lean Directory has no proof bound to the deployed bytecode, and nothing here links that program to commit `3d69122`.

## Licence

The files under `crate/src/curve/` and `crate/src/utils/` are copied from raydium-cp-swap under the Apache License 2.0 (`LICENSE`). `NOTICE` lists the changes.
