# Prove guide

`lean-solana prove` checks that your plain-Rust logic functions refine a Lean Directory spec. You keep the program's decisions (guards, debits, credits, splits) in a small Rust crate with no build scripts or proc macros anywhere in its dependency graph, your Anchor handlers call it, and `prove` shows in Lean that each function returns what the spec returns, rejects when the spec rejects, and never panics.

Command reference, runners and the Docker isolation model are in [packages/prove/README.md](../packages/prove/README.md), along with a full receipt from a real run on `packages/share-math/rust-core`. The receipt's top level is `ok`, `mode`, `runner`, `targetDir`, `gitCommit`, `toolchains` (with `requiresMathlib` and `mathlibRev`), `buildConfig`, `coverage`, `obligations`, `verification` (with `theoremNames`, `theoremCount`, `sourceSha256` and `kernelReplay`), `proven`, `trusted` and `timings` (wall-clock milliseconds for translate, Aeneas, lake, audit, replay and the whole run; `null` for a stage that did not run).

## What is checked and what is trusted

For each obligation `prove` states a theorem of this form (token-vault withdraw shown):

```
∀ v signer amount, withdraw v signer amount ⦃ r => match r with
  | .Ok w  => spec (v, signer, amount) = some (w as spec state)
  | .Err _ => spec (v, signer, amount) = none ⦄
```

The triple also rules out panics: Aeneas turns an overflowing `+`, `-` or `*`, an out-of-bounds index and an explicit `panic!` into `fail`, which the triple does not allow. An `as` cast truncates and `wrapping_*` operations wrap, as in Rust, so they are not failures. Pubkeys are compared through an arbitrary injective encoding, so the proof holds for every key.

The Lean kernel checks the proof, and after the build `leanchecker` replays every untrusted module again (the crate modules, `Expected`, `Bridge` and your proof files), one process per module. A replay failure fails every obligation, so a proof that switched the kernel check off cannot pass. The result rests on Charon and Aeneas translating Rust correctly, on the std-function models listed in the receipt's `trusted` field, on the spec definitions themselves, and on your program calling these functions. The Anchor handler (account loading, signer flags, lamport and token movement) is outside the theorem. Keep it thin.

## Offered specs and what the Err side means

| Slug | Rust signature the script expects | `Err` side |
|---|---|---|
| `token-vault.withdraw` | `fn(Vault, Pubkey, u64) -> Result<Withdrawn, E>` | exactly when the spec rejects |
| `token-vault.deposit` | `fn(Vault, u64) -> Result<Vault, E>` | only when the new balance would pass `u64::MAX` |
| `fee-split.split` | `fn(Splitter) -> Result<Splitter, E>` | only when the spec rejects or a new balance would pass `u64::MAX` |
| `escrow.settle` | `fn(Escrow, Pubkey, u64 payment) -> Result<Settled, E>` | exactly when the spec rejects |
| `escrow.cancel` | `fn(Escrow, Pubkey) -> Result<Cancelled, E>` | exactly when the spec rejects |
| `timelock.claim` | `fn(TimeLock, Pubkey, u64 slot, u64 amount) -> Result<Claimed, E>` | exactly when the spec rejects |
| `share-math.deposit` | `fn(Vault, u64 assets) -> Result<(Vault, u64), E>` | only when the spec rejects, the checked `u128` share computation overflows, or a new total passes `u64::MAX` |
| `share-math.redeem` | `fn(Vault, u64 shares) -> Result<(Vault, u64), E>` | only when the spec rejects or the checked `u128` payout computation fails |
| `amm-cp.trading-fee` | `Fees::trading_fee(u128 amount, u64 rate) -> Option<u128>` | `None` exactly when `amount * rate + 1_000_000` passes `u128::MAX`; never panics |
| `amm-cp.swap-base-input` | `ConstantProductCurve::swap_base_input_without_fees(u128 input, u128 input_vault, u128 output_vault) -> u128` | no `Option`; the theorem assumes `input * output_vault <= u128::MAX`, `input_vault + input <= u128::MAX` and `input_vault + input > 0`, and outside this domain the function is not covered by this proof |
| `amm-cp.lp-to-tokens` | `ConstantProductCurve::lp_tokens_to_trading_tokens(u128 lp, u128 supply, u128 vault_0, u128 vault_1, RoundDirection) -> Option<TradingTokenResult>` | `None` exactly when `lp * vault_0` or `lp * vault_1` passes `u128::MAX` or `supply = 0`; never panics |
| `svm-transfer.transfer-lamports` | `fn(&mut AccountInfo, &mut AccountInfo, u64 amount, &[u8; 32] program_id) -> Result<(), E>` over the shim `AccountInfo` (see below) | exactly when `SvmModel.Transfer.transferLamports` rejects, and then both accounts come back unchanged; never panics |
| `stake-pool.*` (11 slugs) | The upstream signatures of SPL Stake Pool's pool-token maths (`Fee::apply` and the `StakePool::calc_*` helpers), see [docs/case-studies/spl-stake-pool](case-studies/spl-stake-pool/README.md) | the `Option` result equals the spec's, so `None` exactly when the spec says so; never panics |

The struct fields must match the reference types in `packages/vault-specs/rust-core/src/` and `packages/share-math/rust-core/src/` by name and type (`Pubkey = [u8; 32]`, amounts `u64`, basis points `u16`, flags `bool`; the share-math `Vault` has `total_assets`, `total_shares`, `v_assets`, `v_shares`). The error enum is yours; the theorem does not look at which variant you return. Your module and function names are free: pass `--spec token-vault.withdraw=my_mod::take` when they differ from the defaults.

The `amm-cp` family fits Raydium-shaped signatures: the upstream module paths (`curve::fees`, `curve::constant_product`), `u128` arguments, and upstream's `RoundDirection` and `TradingTokenResult` types. [docs/case-studies/raydium-cp-swap](case-studies/raydium-cp-swap/README.md) runs it on three functions extracted from Raydium CP-Swap. When a theorem has a precondition, the receipt's `proven` line carries it in words and `trusted` adds a line saying callers stay inside it, which is checked by reading and is not proven.

The specs live in `packages/vault-specs/VaultSpecs/` (token vault, fee splitter, escrow, timelock), `packages/share-math/ShareMath/` (virtual-offset share conversion), `packages/amm-math/AmmMath/ConstantProduct.lean` (constant-product fee, swap and LP conversion) and `packages/share-math/ShareMath/StakePool.lean` (SPL Stake Pool pool-token maths).

## Lamport transfers over the AccountInfo shim (`svm-transfer`)

Trust boundary: `svm-transfer` proves Rust written against a small shim with plain fields (accounts passed as `&mut` structs), not the real `solana_program::AccountInfo`, whose lamports and data sit behind `Rc<RefCell<...>>` borrows. Aeneas translates a write through `RefCell` as no write at all, so the real type cannot be proven this way today (the spike notes are kept privately). Your program proves its logic core against the shim; the adapter that copies real `AccountInfo` fields into the shim and back is not proven, and the receipt's `trusted` field says so.

The shim and a reference handler are in `packages/prove/test/fixtures/svm-transfer`:

```rust
pub type Pubkey = [u8; 32];
pub struct AccountInfo { pub key: Pubkey, pub owner: Pubkey, pub lamports: u64, pub is_signer: bool, pub is_writable: bool, pub executable: bool }
pub fn transfer_lamports(from: &mut AccountInfo, to: &mut AccountInfo, amount: u64, program_id: &Pubkey) -> ProgramResult
```

Field names and types must match. The error enum is yours; leave off `#[derive(Debug)]`, which pulls in an unmodelled `core.fmt` function. The theorem says the handler never panics, and:

- on `Ok`: `from` loses exactly `amount`, `to` gains exactly `amount`, the sum is unchanged, no other field changes, and `transferLamports` accepts with the same post-states;
- on `Err`: `transferLamports` rejects and both accounts come back unchanged.

`SvmModel.Transfer.transferLamports` (`packages/svm-model/SvmModel/Transfer.lean`) is `SvmModel.Execution.debitCreditTransfer` (owner is the caller, source signed, both writable, neither executable, `amount <= from.lamports`) plus two guards the `Nat` model leaves out: distinct keys (two `&mut` shims with one key would be one account on chain) and a credit that fits in `u64`. The handler therefore checks the signer, both writable flags, both executable flags (the shim has no runtime to refuse them), the owner and distinct keys, and uses `checked_sub` and `checked_add` before writing either balance. Keys reach the model as little-endian base-256 numbers, an injective encoding. Four mutants in `fixtures/svm-transfer/src/mutants.rs` (no debit, no signer check, self-transfer allowed, `>=` balance guard) each fail on the clause they break.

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

1. Put the logic in its own crate: plain structs, `u8`/`u16`/`u64`/`u128`/`bool`/`[u8; 32]`, `Result<T, E>` with your own error enum. Keep it free of registry dependencies if you can. `prove` refuses the crate if any package in its resolved graph has a build script or a proc macro, and calls into registry crates are not translated. Helper crates reached by `path` dependencies (in the same Cargo workspace) are staged and translated with it: see "Workspaces" below.
2. Write each operation as a pure function from the old state and inputs to `Result<NewState, Error>`. Pass the signer key, the current slot and amounts as arguments; do not read `Clock` or accounts inside.
3. In the Anchor crate, each handler copies the account into the core struct, calls the core function, maps the error, writes the result back, then moves lamports or tokens. `packages/vault-specs/anchor/*.rs` and `packages/share-math/anchor/src/lib.rs` follow this pattern, with `apply_*` functions and wrapper tests that check the right arguments reach the core and errors propagate with state unchanged.
4. Keep `crate-type` as you need it. `prove` copies the crate and forces `crate-type = ["lib"]` in the copy, since Charon cannot link a `cdylib`. Your `Cargo.toml` is never edited.
5. If the logic differs by feature, pass the same `--features` and `--no-default-features` you deploy with. The receipt records them, and the obligations are proved for that configuration only.

## Workspaces

Run `prove` on the logic crate's directory, also inside a workspace (`lean-solana prove crates/logic --spec share-math`). `prove` stages the logic crate, every crate it reaches through `path` dependencies, and a pruned copy of the workspace `Cargo.toml`, all at their workspace paths. Other members, such as the Anchor program, are left out. `version.workspace = true`, `[workspace.dependencies]` and `[workspace.package]` work as usual. Functions in the staged helper crates are translated with the logic crate and are part of the proof: a bug in a helper fails the obligation that calls it. The receipt's `buildConfig.stagedCrates` lists what was staged, and `verification.sourceSha256` covers all of it. A crate outside any workspace stages exactly as before.

The run is refused before anything compiles when:

- **a helper crate has a `[features]` table or an `optional` dependency.** Your Anchor program could turn on a helper feature that the proof build leaves off; only the logic crate's features are pinned.
- **any staged manifest has a `[target]` or `[target.*]` table**, dotted keys under `[target]` included. Host and SBF builds would pick different dependencies.
- **any staged manifest sets `cargo-features`, or a `[profile.*]` setting outside a safe list.** Only `overflow-checks = true`, `debug-assertions = true`, `opt-level`, `lto`, `codegen-units`, `incremental`, `strip`, `debug` and `split-debuginfo` pass. `overflow-checks = false` or `panic = "unwind"` in release would make the deployed program behave differently from the one proved.
- **a `.cargo/config`, `.cargo/config.toml`, `rust-toolchain` or `rust-toolchain.toml` sits anywhere in the workspace or in any directory above it**, up to the filesystem root. Cargo and rustup read these from every parent of the directory they build in, so they could give the deployed build flags (`--cfg feature="x"`), a rustc wrapper or a toolchain the proof build never sees. `$CARGO_HOME/config.toml` is machine configuration and is not checked, like `RUSTFLAGS`.
- **`[patch]` or `[replace]` has a `path` entry.** It brings in code from outside the staged crates.
- **a `path` dev-dependency exists.** Cargo resolves dev-dependencies during staging checks, and they can change features of shared crates. Move test helpers to a registry crate or into `#[cfg(test)]` modules.
- **a path dependency leaves the workspace** (or, with no workspace, leaves the crate directory). Put sibling crates in one workspace.
- **a staged crate holds a symlink**, or a planted `.llbc`, `.lean`, `.olean`, `.cargo/` or `rust-toolchain` file. A `.cargo` directory or `rust-toolchain` file at the workspace root is refused too, because a cargo config there can set `--cfg` flags for the real build.
- **a staged manifest uses a quoted key (`"optional" = true`), a multi-line string, or any key before its first `[table]` header** (`features.x = []`, `dependencies = { ... }`; an empty `cargo-features = []` is fine). The line scan could read such a key under the wrong table.
- **a helper crate has any `optional` dependency, registry ones included.** Cargo turns it into a feature your Anchor program could turn on.
- **a `[lib]` or `[[bin]]` `path` is not a `.rs` file under `src/`.**
- **any staged `.rs` file uses `cfg` with anything other than `feature = "..."`, `test`, `all`, `any` and `not`** (`not(test)` is refused). This includes `cfg_attr` predicates and `cfg` nested inside them, and `cfg!`. A `target_os`, `target_arch` or `debug_assertions` branch would compile differently on the host than in the deployed program.
- **a staged `.rs` file uses the word `include`** (comments included). `include!` loads source the scan cannot see.
- **a staged `.rs` file calls `env!`, `option_env!` or `file!`**, imports one of them (or `include_str`/`include_bytes`) in a `use`, or calls a macro through a metavariable (`$name!`). They read the build environment or the path rustc was given, so a constant could differ between the proof build and the deployed build. `env` as an ordinary name is fine.
- **`include_str!` or `include_bytes!` takes anything but one literal path to a file inside the same staged crate.** An absolute path or one that climbs out of the crate reads a file the proof build does not stage. Inside a file-level `#[cfg(test)] mod` (compiled in neither build) these macro rules do not apply.
- **a staged `.rs` file has `path = "..."`**, as in `#[path = "body.inc"] mod body;` or inside `cfg_attr`. That loads a module file of any name. `let path = ...` is fine.

Rust rules apply to `.rs` files. Every other staged file is scanned for `cfg` only, whatever its extension, so shell scripts and YAML files with `env` in them pass. `Cargo.toml`, `Cargo.lock`, `.md` files and README, LICENSE, NOTICE, COPYING, AUTHORS and CHANGELOG files are not scanned. Each staged file is read once: the bytes that are scanned are the bytes hashed and staged.

Known limits:

- Charon builds the dev profile and `cargo build-sbf` builds release. With Cargo's default release profile, overflow checks are off, so plain `+`, `-` and `*` wrap in the deployed program where the proof treats overflow as a failure, and `debug_assert!` is compiled out of the deployed program but present in the proof. A proof that shows a function never fails is unaffected. Where an obligation allows a failure, a debug assertion or an overflow can count as that failure while the deployed program returns a wrapped or unchecked result. Set `overflow-checks = true` in the program's release profile and keep `debug_assert!` out of the proved code.
- A helper crate whose `[lib] name` differs from its package name is not translated, and the run fails at the axiom audit. Registry dependencies are not scanned for `cfg`.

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
- `prove` translates the target crate and the path-dependency crates it stages from the same workspace. Calls into registry crates are not translated.

## Checked arithmetic library (`ProveLib/Arithmetic.lean`)

`ProveLib.Arith` restates Aeneas's generic specs for unsigned `checked_add`, `checked_sub`, `checked_mul`, `checked_div` and `checked_rem` as `iff` rewrites, once for every width (`u8` to `u128` and `usize`). It also has `checked_div_val` for a division returned as the result, and `checked_mul_cast_iff`: two values widened to a type at least as wide as their summed bit widths (a `u64` times a `u64` as `u128`) multiply without overflow, with the product bound `scalar_tac` needs later. Widening casts use Aeneas's own `UScalar.cast_val_mod_pow_greater_numBits_eq`. The file sets no `simp` or `scalar_tac` attributes, and `Common.lean` does not import it, so it changes no other family's proofs.

The `prove_checked [defs] [specs]` tactic unfolds the per-width wrappers (`U64.checked_add` and so on) to the generic operations, splits every `if` and `match`, rewrites each checked result with the lemmas above, unfolds `specs` and closes with `scalar_tac`. A new family imports `ProveLib.Arithmetic` and defines its script as `prove_checked` plus its own rewrites in the `specs` list; `prove_stake_pool` is `prove_checked [defs] [specs, ProveLib.StakePool.ceilDiv_ite]`. Only the stake-pool family uses it so far, so treat `prove_checked` as unproven for other shapes until a second family uses it. Signed checked, saturating and the division remainder bound the AMM ceiling needs are not in the file yet.

## Reading a failure

A failed obligation's `reason` is the Lean error. Its last goal (`⊢ …`) is the spec clause your code does not meet, in terms of your inputs (`v✝`, `signer✝`, `amount✝`). For example, a withdraw without a signer check fails with `⊢ signer✝ = v✝.authority`. The human output (`prove` without `--json`) prints those goal lines under each failed obligation.

For the stake-pool family, a failed obligation also carries a counterexample when one is found, printed under it: `fee_floor(fee=1/2, amt=1) returned Some(0), spec says Some(1)`, or `no counterexample found in 2000 inputs`. The search tests the checked statement on 2000 generic boundary and seeded random inputs, runs only after the verdict is final, and never changes a status or the exit code. It is bounded by `timeout` (15 s) and `prlimit --as` (10 GiB of address space, which is not a cap on resident memory). Other families and author specs print `counterexample search is not available for this spec`. "No counterexample found" does not mean the function is correct; when you see it, suspect the proof script before your code. Details: [packages/prove/README.md](../packages/prove/README.md#counterexamples).

If the goal looks true for your code, the script may not handle your shape. You can supply a proof yourself: put Lean files in a directory, state the theorem inside `namespace UserProofs` with the family macro the bridge uses (for example `refines_token_vault_withdraw token_vault_withdraw_refines my_crate.token_vault.withdraw := by ...`, see `packages/prove/lean/ProveLib/`), and pass `--proofs <dir>`. The bridge then uses your theorem for that obligation. Proof files may only state and prove theorems: `prove` refuses files with macros, syntax or notation, `set_option`, axioms, attributes (except `@[step]`, `@[scalar_tac ...]` and `@[simp]`), quoted identifiers (`«...»`), instances, `open ... in` (on one line or split over several), every `#` command (`#guard` and `#eval` evaluate code while the file builds), `native` in any form (`decide +native`, `native_decide`, `Lean.ofReduceBool`), the words `IO`, `EIO`, `BaseIO` and anything containing `unsafe`, `meta`, a `module` header or meta-level imports. Every `import` must start its line, so `public import`, `meta import`, `import all` and the word `import` inside a comment are refused too. After the build it checks that each theorem's statement equals the trusted statement in `Expected.lean` and that every declaration in your files, used or not, depends only on the allowed three axioms. Keep only regular Lean files in the directory (a symlink or subdirectory is refused), and do not name one `Expected.lean`, `Audit.lean` or `Bridge.lean`. The full rule list is in [packages/prove/README.md](../packages/prove/README.md#statement-audit-and-proof-file-rules).

## No Lean needed: no-panic

To check that a function can never panic (an overflowing `+`, `-` or `*`, an index out of bounds, an `unwrap` of `None`) or loop forever, for any input:

```
lean-solana prove crate --spec no-panic=escrow::claim
```

`prove` writes that statement itself and proves it. Nothing is said about what the function returns. If it fails, the printed goal is the condition the code does not handle: `⊢ ↑x1 ≤ ↑x0` means `balance - amount` overflows when `amount > balance`. Generic functions are not supported yet. Loops over a range with known bounds (`for i in 0..4`) are unrolled; a `while` loop or a range whose end is not known stops the proof. The functions it calls are proved first and reused where they hold for every input; a helper that only works for some inputs (an index helper, say) is checked at each call instead. A function that allocates (`Vec` and the like) is proven on the assumption that every allocation succeeds, because the translation treats allocation that way: the result lists each allocating call it relied on, and on Solana a Vec that outgrows the 32 KiB heap still aborts. Solana's compute budget and stack limits are not checked. Details: [packages/prove/README.md](../packages/prove/README.md#no-panic-and-scaffold).

## Your own spec (`--spec-file`)

When no offered family fits a function, you can write the statement yourself and prove the function against it. Start from a generated file:

```
lean-solana prove scaffold crate --fn ledger::debit
lean-solana prove crate --spec-file debit_spec.lean --spec author.debit=ledger::debit
```

`scaffold` writes `debit_spec.lean` with the import, the names and a `True` for each result case. As written it proves as is (it only says the function returns). Replace each `True` with what the function must do and run it again. A proof file is optional: with no `--proofs`, `prove` tries the shared proof script on your statement and prints the goal it cannot close. A finished spec looks like this, written by hand or from the scaffold:

```
lean-solana prove crate --spec-file ledger_spec.lean --spec author.debit=ledger::debit
```

`ledger_spec.lean` imports your crate's translated module and defines the statement in `namespace CustomSpec`:

```lean
import CustomSpecSample.Funs
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace CustomSpec
def debit_spec : Prop :=
  ∀ balance amount : U64, custom_spec_sample.ledger.debit balance amount ⦃ r => match r with
    | some b => amount.val ≤ balance.val ∧ b.val = balance.val - amount.val
    | none => balance.val < amount.val ⦄
end CustomSpec
```

If the shared script cannot prove it, write the proof yourself: it goes in `proofs/` (pass `--proofs proofs/`), as `theorem ledger_debit_refines : CustomSpec.debit_spec` inside `namespace UserProofs` (the file may `import CustomSpec` and `ProveLib.Common`; `prove_refines [fn] [CustomSpec.debit_spec]` handles simple shapes). The spec file follows the proof-file rules and may not use `sorry`, `sorryAx` or `admit`. A run is all author specs or none: mixing `author.*` with Lean Directory specs is refused.

What a pass means: Lean checked that the translated function satisfies the statement in your file, nothing more. The receipt records the file name and its sha256 and says "satisfies the author-supplied statement", never "refines". The registry badge is grey (`N fns meet author spec <hash>`), never green. `prove` only checks that the statement mentions the bound function. A tautology or an impossible precondition passes and gets the same label, so anyone relying on the result has to read the spec file. Details are in [packages/prove/README.md](../packages/prove/README.md#author-specs---spec-file).

A worked example you can copy, an escrow claim with its crate, spec and proof: [docs/examples/escrow-claim](./examples/escrow-claim/README.md).

## Code the translator cannot read: sealed functions and tested models

Aeneas refuses `unsafe` code, and `prove` refuses dependencies with build scripts, which rules out most hashers. Two flags let a proof go past them, each written into the receipt as an assumption:

- `--seal <pattern>` leaves one of your crate's functions untranslated, and `--assume-returns <rust::path>` states a contract for it: it returns on every input, and the same arguments give the same value. Nothing else about its value is used.
- `--model <rust::path>=<name>` proves a function through a safe stand-in written beside it. A crate test whose name contains the model's name must pass on the unchanged source first, in its own container under Docker (WSL and local runs need `--allow-host-tests`).

Each proven line then ends "given N stated contracts and M tested models", and `assumptions` in the receipt names them. A contract or a model is an assumption, not a proof: read them before relying on the result. Details: [packages/prove/README.md](../packages/prove/README.md). A worked example with both, winterwallet's signature check: [docs/case-studies/winterwallet](./case-studies/winterwallet/README.md).

## Wrappers, annotations and the registry

`prove` lints the Anchor crate next to the logic crate (or `--wrappers <dir>`): each handler is listed in `coverage.wrapperLinks` with the logic functions it calls. The run fails if a handler annotated with `// @lean-theorem` does not reach the logic crate through an `apply_*` function, if a handler writes an account field outside the `apply_*` call chain, or if a handler computes amounts itself. The reference wrappers in `packages/vault-specs/anchor` and `packages/share-math/anchor` show the pattern: the handler calls `apply_x(&mut ctx.accounts.vault, ...)`, and only `apply_x` and the `store` it calls write fields. `lean-solana audit-annotations <dir>` checks that every `// @lean-theorem` comment names a real spec theorem. `--emit-attestation <path>` writes the inputs-only `registry/programs/<programId>.json` template once a run passes; you fill in the deployed-program fields, and CI derives the theorems, counts and digests when it reproduces the run.

## Exit codes

`0` every obligation proven and the wrapper lint is clean. `1` a proof failed, the wrapper lint failed, or the crate, spec or a proof file was refused. `2` no prove toolchain is available (run `lean-solana prove doctor`).

## Setup cost

Cold setup is about 41 minutes and 16 GB: Lean 4.36.0 and the Mathlib cache, the Aeneas release, Charon built from source at the pinned commit, and one Charon run that builds a `miri` sysroot for `core`. After that a crate takes about 27 seconds plus a few seconds per obligation; the six vault-specs obligations take 60 to 105 seconds through WSL on a 16 GB laptop. Peak memory is about 3.1 GB for the stake-pool case study with kernel replay (measured 4 Dec 2026 in a 4 GB WSL).

Run `lean-solana prove doctor` to see which runner is ready and the exact steps for the others. It also prints a `memory:` line with the memory available to that runner and warns below 3 GiB: the stake-pool case study peaked at 3.1 GB inside a 4 GB WSL, and kernel replay adds a step of about 2.2 GB after the build.

On WSL and local runners, runs on one machine share `~/.leansvm-prove/ws`. Each stage holds a `flock` on `~/.leansvm-prove/ws.lock`, so a second run waits for the first stage by stage (up to an hour) and the lock clears if a run is killed.

`lean-solana prove setup --runner docker` pulls the prebuilt image `ghcr.io/kaylum54/leansvm-prove@sha256:4d7cc65964bec47a6120a5a02a3e34c0e063b7bc6d9546afa998b0b303281559` (about 4.4 GB to download, 19.6 GB on disk), and receipts record that digest. To build it yourself instead, run `docker build -f packages/prove/docker/Dockerfile.aeneas -t leansvm-prove:bdd300b packages/prove/docker` (about 41 minutes) and set `LEANSVM_PROVE_IMAGE=leansvm-prove:bdd300b`. There is no prebuilt WSL bundle; on Windows use Docker Desktop for the fast, isolated route.
