# Prove guide

`lean-solana prove` checks that your plain-Rust logic functions refine a Lean Directory spec. You keep the program's decisions (guards, debits, credits, splits) in a small Rust crate with no build scripts or proc macros anywhere in its dependency graph, your Anchor handlers call it, and `prove` shows in Lean that each function returns what the spec returns, rejects when the spec rejects, and never panics.

Command reference, runners and the Docker isolation model are in [packages/prove/README.md](../packages/prove/README.md), along with a full receipt from a real run on `packages/share-math/rust-core`. The receipt's top level is `ok`, `mode`, `runner`, `targetDir`, `gitCommit`, `toolchains` (with `requiresMathlib` and `mathlibRev`), `buildConfig`, `coverage`, `obligations`, `verification` (with `theoremNames`, `theoremCount` and `sourceSha256`), `proven` and `trusted`.

## What is checked and what is trusted

For each obligation `prove` states a theorem of this form (token-vault withdraw shown):

```
∀ v signer amount, withdraw v signer amount ⦃ r => match r with
  | .Ok w  => spec (v, signer, amount) = some (w as spec state)
  | .Err _ => spec (v, signer, amount) = none ⦄
```

The triple also rules out panics: Aeneas turns an overflowing `+`, an out-of-range cast and an explicit `panic!` into `fail`, which the triple does not allow. Pubkeys are compared through an arbitrary injective encoding, so the proof holds for every key.

The Lean kernel checks the proof. The result rests on Charon and Aeneas translating Rust correctly, on the std-function models listed in the receipt's `trusted` field, on the spec definitions themselves, and on your program calling these functions. The Anchor handler (account loading, signer flags, lamport and token movement) is outside the theorem. Keep it thin.

## Offered specs and what the Err side means

| Slug | Rust signature the script expects | `Err` side |
|---|---|---|
| `token-vault.withdraw` | `fn(Vault, Pubkey, u64) -> Result<Withdrawn, E>` | exactly when the spec rejects |
| `token-vault.deposit` | `fn(Vault, u64) -> Result<Vault, E>` | only when the new balance would pass `u64::MAX` |
| `fee-split.split` | `fn(Splitter) -> Result<Splitter, E>` | only when the spec rejects or a new balance would pass `u64::MAX` |
| `escrow.settle` | `fn(Escrow, Pubkey) -> Result<Settled, E>` | exactly when the spec rejects |
| `escrow.cancel` | `fn(Escrow, Pubkey) -> Result<Cancelled, E>` | exactly when the spec rejects |
| `timelock.claim` | `fn(TimeLock, Pubkey, u64 slot, u64 amount) -> Result<Claimed, E>` | exactly when the spec rejects |
| `share-math.deposit` | `fn(Vault, u64 assets) -> Result<(Vault, u64), E>` | only when the spec rejects, the checked `u128` share computation overflows, or a new total passes `u64::MAX` |
| `share-math.redeem` | `fn(Vault, u64 shares) -> Result<(Vault, u64), E>` | only when the spec rejects or the checked `u128` payout computation fails |
| `amm-cp.trading-fee` | `Fees::trading_fee(u128 amount, u64 rate) -> Option<u128>` | `None` exactly when `amount * rate + 1_000_000` passes `u128::MAX`; never panics |
| `amm-cp.swap-base-input` | `ConstantProductCurve::swap_base_input_without_fees(u128 input, u128 input_vault, u128 output_vault) -> u128` | no `Option`; the theorem assumes `input * output_vault <= u128::MAX`, `input_vault + input <= u128::MAX` and `input_vault + input > 0`, and outside this domain the function is not covered by this proof |
| `amm-cp.lp-to-tokens` | `ConstantProductCurve::lp_tokens_to_trading_tokens(u128 lp, u128 supply, u128 vault_0, u128 vault_1, RoundDirection) -> Option<TradingTokenResult>` | `None` exactly when `lp * vault_0` or `lp * vault_1` passes `u128::MAX` or `supply = 0`; never panics |

The struct fields must match the reference types in `packages/vault-specs/rust-core/src/` and `packages/share-math/rust-core/src/` by name and type (`Pubkey = [u8; 32]`, amounts `u64`, basis points `u16`, flags `bool`; the share-math `Vault` has `total_assets`, `total_shares`, `v_assets`, `v_shares`). The error enum is yours; the theorem does not look at which variant you return. Your module and function names are free: pass `--spec token-vault.withdraw=my_mod::take` when they differ from the defaults.

The `amm-cp` family fits Raydium-shaped signatures: the upstream module paths (`curve::fees`, `curve::constant_product`), `u128` arguments, and upstream's `RoundDirection` and `TradingTokenResult` types. [docs/case-studies/raydium-cp-swap](case-studies/raydium-cp-swap/README.md) runs it on three functions extracted from Raydium CP-Swap. When a theorem has a precondition, the receipt's `proven` line carries it in words and `trusted` adds a line saying callers stay inside it, which is checked by reading and is not proven.

The specs live in `packages/vault-specs/VaultSpecs/` (token vault, fee splitter, escrow, timelock), `packages/share-math/ShareMath/` (virtual-offset share conversion) and `packages/amm-math/AmmMath/ConstantProduct.lean` (constant-product fee, swap and LP conversion).

## The bar each family passed

Each offered family was run against its reference function, perturbed correct variants and buggy variants, all with the same script and no hand edits. The variants are in `packages/vault-specs/test/prove-variants/` and `packages/prove/test/fixtures/share_math_variants.rs`, and the live test in `packages/prove/test/prove.test.mjs` runs them. Correct and buggy variants run in separate builds, because one failing obligation leaves every other obligation in the same build uncertified.

| Family | Proven (reference + correct variants) | Rejected bugs, with the goal left by the failed proof |
|---|---|---|
| token-vault withdraw | reference, reordered guards, `match` on `checked_sub`, folded guard | no signer check: `⊢ signer = v.authority`; debits half: `⊢ balance - amount = balance - amount / 2` |
| token-vault deposit | reference, `match` on `checked_add`, headroom check | unlocks the vault: `⊢ v.locked = false`; credits 99%: `⊢ amount - amount / 100 = amount` |
| fee-split | reference, remainder form, mutable copy | drops the rounding dust (treasury sum goal); accepts bps that do not sum to 10 000: `⊢ treasury_bps + creator_bps = 10000 ∧ …` |
| escrow settle / cancel | references, folded settle, signer-first cancel | settle without signer: `⊢ signer = e.taker`; settles twice: `⊢ e.settled = false`; cancel pays the taker: `⊢ maker_deposit = 0` |
| timelock claim | reference, inlined vesting, remaining-amount form | claims before the cliff: `⊢ cliff_slot ≤ slot`; ignores already claimed: `⊢ claimed + amount ≤ total_allocation …` |
| share-math deposit / redeem | references, inlined deposit, reordered redeem | deposit rounds shares up, redeem rounds assets up, deposit accepts zero shares; each fails on the arithmetic goal of the clause it breaks |
| amm-cp | the three functions in `docs/case-studies/raydium-cp-swap/crate` | ten mutants in `packages/prove/test/fixtures/amm_cp_mutants.rs` (fee rounded down, fee without the addition check, swap rounded up, LP ceiling without its bump, LP floor rounded up, zero supply accepted, and others); all ten fail, some on the broken clause and some on a tactic limit, and each has a concrete counterexample in its Rust tests |

The share-math script is the generic one plus two floor-division facts (`0 < p / d` when `0 < d ≤ p`, in both conversion directions) and a lemma that redeeming more shares than exist is rejected by the spec. The `u128 -> u64` `try_from` model states the value link in a `match`, so it survives the case split on the result.

## How to structure an Anchor program for prove

Aeneas cannot translate an Anchor handler body (our spike confirmed it). So:

1. Put the logic in its own crate: plain structs, `u8`/`u16`/`u64`/`u128`/`bool`/`[u8; 32]`, `Result<T, E>` with your own error enum. Keep it free of dependencies if you can. `prove` refuses the crate if any package in its resolved graph has a build script or a proc macro, and calls into other crates are not translated anyway.
2. Write each operation as a pure function from the old state and inputs to `Result<NewState, Error>`. Pass the signer key, the current slot and amounts as arguments; do not read `Clock` or accounts inside.
3. In the Anchor crate, each handler copies the account into the core struct, calls the core function, maps the error, writes the result back, then moves lamports or tokens. `packages/vault-specs/anchor/*.rs` and `packages/share-math/anchor/src/lib.rs` follow this pattern, with `apply_*` functions and wrapper tests that check the right arguments reach the core and errors propagate with state unchanged.
4. Keep `crate-type` as you need it. `prove` copies the crate and forces `crate-type = ["lib"]` in the copy, since Charon cannot link a `cdylib`. Your `Cargo.toml` is never edited.
5. If the logic differs by feature, pass the same `--features` and `--no-default-features` you deploy with. The receipt records them, and the obligations are proved for that configuration only.

## Rust shapes the scripts handle

These are handled by the shipped scripts:

- `checked_add`, `checked_sub`, `checked_mul` followed by `.ok_or(E)?`, or matched with `match`;
- early `return Err(..)` guards in any order, folded `a || b` guards, `if`/`else` chains;
- struct update syntax `Vault { balance, ..v }` and `let mut next = v; next.balance = ..;`;
- `u128` intermediates cast back with `as u64` after a bound is established, or with `u64::try_from(x)`;
- `[u8; 32]` keys compared with `==` or `!=`.

Known limits:

- `saturating_add` and `saturating_sub` have no Aeneas step lemma yet; use `checked_*`.
- A `bool` local built as `!a && !b` makes this Aeneas release emit Lean that does not compile. Write `!(a || b)`.
- Combining a state flag and the signer comparison in one `&&` guard (`if !(open && signer == maker)`) leaves a goal the script does not close. Use separate guards.
- `prove` checks one crate. Calls into other crates are not translated.

## Reading a failure

A failed obligation's `reason` is the Lean error. Its last goal (`⊢ …`) is the spec clause your code does not meet, in terms of your inputs (`v✝`, `signer✝`, `amount✝`). For example, a withdraw without a signer check fails with `⊢ signer✝ = v✝.authority`. The human output (`prove` without `--json`) prints those goal lines under each failed obligation.

If the goal looks true for your code, the script may not handle your shape. You can supply a proof yourself: put Lean files in a directory, state the theorem inside `namespace UserProofs` with the family macro the bridge uses (for example `refines_token_vault_withdraw token_vault_withdraw_refines my_crate.token_vault.withdraw := by ...`, see `packages/prove/lean/ProveLib/`), and pass `--proofs <dir>`. The bridge then uses your theorem for that obligation. Proof files may only state and prove theorems: `prove` refuses files with macros, syntax or notation, `set_option`, axioms, attributes, instances, `open ... in`, `#` commands or meta-level imports, and after the build it checks that each theorem's statement equals the trusted statement in `Expected.lean` and that every declaration in your files, used or not, depends only on the allowed three axioms. Keep only Lean files in the directory, and do not name one `Expected.lean`, `Audit.lean` or `Bridge.lean`. The full rule list is in [packages/prove/README.md](../packages/prove/README.md#statement-audit-and-proof-file-rules).

## Wrappers, annotations and the registry

`prove` lints the Anchor crate next to the logic crate (or `--wrappers <dir>`): each handler is listed in `coverage.wrapperLinks` with the logic functions it calls. The run fails if a handler annotated with `// @lean-theorem` does not reach the logic crate through an `apply_*` function, if a handler writes an account field outside the `apply_*` call chain, or if a handler computes amounts itself. The reference wrappers in `packages/vault-specs/anchor` and `packages/share-math/anchor` show the pattern: the handler calls `apply_x(&mut ctx.accounts.vault, ...)`, and only `apply_x` and the `store` it calls write fields. `lean-solana audit-annotations <dir>` checks that every `// @lean-theorem` comment names a real spec theorem. `--emit-attestation <path>` writes the inputs-only `registry/programs/<programId>.json` template once a run passes; you fill in the deployed-program fields, and CI derives the theorems, counts and digests when it reproduces the run.

## Exit codes

`0` every obligation proven and the wrapper lint is clean. `1` a proof failed, the wrapper lint failed, or the crate, spec or a proof file was refused. `2` no prove toolchain is available (run `lean-solana prove doctor`).

## Setup cost

Cold setup is about 41 minutes and 16 GB: Lean 4.36.0 and the Mathlib cache, the Aeneas release, Charon built from source at the pinned commit, and one Charon run that builds a `miri` sysroot for `core`. After that a crate takes about 27 seconds plus a few seconds per obligation; the six vault-specs obligations take 60 to 105 seconds through WSL on a 16 GB laptop. Peak memory of the Lean build is about 1.3 GB.

Run `lean-solana prove doctor` to see which runner is ready and the exact steps for the others.
