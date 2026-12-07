# @leansvm/prove

`lean-solana prove` checks that your plain-Rust logic functions refine a Lean Directory spec. It translates a zero-dependency Rust crate with Charon and Aeneas, states one refinement theorem per obligation against the spec, proves it with the shipped script for that spec family, audits each theorem's statement and axioms, lints the Anchor wrappers, and writes a receipt.

```
lean-solana prove packages/vault-specs/rust-core --spec vault-specs --json
lean-solana prove ./logic --spec token-vault.withdraw=vault::take --features strict --no-default-features
lean-solana prove ./logic --spec share-math --wrappers ./anchor --emit-attestation attestation.json
lean-solana prove doctor
lean-solana prove setup [--runner wsl|local|docker] [--image <ref>]
lean-solana audit-annotations packages/vault-specs/anchor [--json]
```

Exit codes: `0` every obligation proven and the wrapper lint is clean; `1` an obligation failed, the wrapper lint failed, or the target, spec or a proof file is invalid; `2` only when no prove toolchain is available.

See [docs/PROVE-GUIDE.md](../../docs/PROVE-GUIDE.md) for the offered specs, how to shape your Rust so the scripts apply, and what a failure looks like.

## Offered specs

| Slug | Default function | Spec |
|---|---|---|
| `token-vault.withdraw` | `token_vault::withdraw` | `VaultSpecs.TokenVault.withdraw` |
| `token-vault.deposit` | `token_vault::deposit` | `VaultSpecs.TokenVault.deposit` |
| `fee-split.split` | `fee_splitter::split` | `VaultSpecs.FeeSplitter.split` |
| `escrow.settle` | `escrow::settle` | `VaultSpecs.Escrow.settle` |
| `escrow.cancel` | `escrow::cancel` | `VaultSpecs.Escrow.cancel` |
| `timelock.claim` | `timelock_vault::claim` | `VaultSpecs.TimeLockVault.claim` |
| `share-math.deposit` | `deposit` (crate root) | `ShareMath.deposit` |
| `share-math.redeem` | `redeem` (crate root) | `ShareMath.redeem` |
| `amm-cp.trading-fee` | `curve::fees::Fees::trading_fee` | `AmmMath.ConstantProduct.tradeFee` |
| `amm-cp.swap-base-input` | `curve::constant_product::ConstantProductCurve::swap_base_input_without_fees` | `AmmMath.ConstantProduct.swapOut` (fee 0), for inputs where `input * output_vault` and `input_vault + input` fit in `u128` and `input_vault + input > 0` |
| `amm-cp.lp-to-tokens` | `curve::constant_product::ConstantProductCurve::lp_tokens_to_trading_tokens` | `AmmMath.ConstantProduct.lpToTokensFloor` / `lpToTokensCeil` |

Families: `token-vault`, `escrow`, `timelock`, `fee-split`, `vault-specs` (the first six), `share-math` (deposit and redeem), `amm-cp` (the three curve helpers). The `amm-cp` specs fit Raydium-shaped signatures only (`u128` arguments, upstream module paths); [docs/case-studies/raydium-cp-swap](../../docs/case-studies/raydium-cp-swap/README.md) runs them on three functions extracted from Raydium CP-Swap. A spec with a precondition puts it in the receipt's `proven` line and adds a `trusted` line saying callers stay inside it. Every obligation slug is `family.operation`, the form registry attestations use.

## Receipt

From `lean-solana prove packages/share-math/rust-core --spec share-math --json` through WSL (lists shortened with `…`):

```json
{
  "ok": true,
  "mode": "aeneas-core-extract",
  "runner": "local-unisolated",
  "targetDir": "…/packages/share-math/rust-core",
  "gitCommit": "69d1147b4fbab4dda648c80489e5d710a22cf1b0",
  "toolchains": { "charon": "0.1.332 (c15e066e00d7e4968a743d5095aa8e14e5a7c530)", "aeneas": "aeneas nightly-2026.12.03-bdd300b",
                  "lean": "leanprover/lean4:v4.36.0", "requiresMathlib": true,
                  "mathlibRev": "v4.36.0@fc4f59e577feb1a4956671bc04ac18aaaf8cd842" },
  "buildConfig": { "crateType": "lib", "features": [], "defaultFeatures": true, "stagedCrates": [{ "name": "share-math-core", "path": "." }] },
  "coverage": {
    "scope": "pure-logic-only",
    "translatedFunctions": ["share_math_core::deposit", "share_math_core::redeem"],
    "wrapperLinks": [{ "handler": "share_vault::deposit", "calls": ["share_math_core::deposit"], "inlineArithmeticFlagged": false }, "…"],
    "wrapperLintErrors": [],
    "outOfScope": ["Anchor macros", "Borsh deserialization", "CPI dispatch", "sBPF compiler"],
    "specsChecked": ["share-math.deposit", "share-math.redeem"]
  },
  "obligations": [
    { "function": "deposit", "spec": "share-math.deposit", "theorem": "ProveBridge.deposit_refines", "status": "proven" },
    { "function": "redeem", "spec": "share-math.redeem", "theorem": "ProveBridge.redeem_refines", "status": "proven" }
  ],
  "verification": {
    "lakeBuildExitCode": 0,
    "theoremNames": ["ProveBridge.deposit_refines", "ProveBridge.redeem_refines"],
    "theoremCount": 2, "sorryCount": 0, "customAxiomCount": 0,
    "axioms": ["Classical.choice", "Quot.sound", "propext"],
    "sourceSha256": "2aede6566e95e3653df4038727ffe7599cdc773b5e9d5f464b0abf829c3a052d"
  },
  "proven": ["Aeneas-translated share_math_core::deposit refines ShareMath.deposit under the Lean 4.36.0 kernel (with Mathlib v4.36.0 in the Aeneas support library)", "…"],
  "trusted": ["rustc MIR, Charon LLBC extraction, Aeneas LLBC-to-Lean translation, and the Aeneas Std library models (scalars, Vec, slices, Option, Result)", "…",
              "prove model (packages/prove/src/bridge.mjs) of core.result.Result.ok"]
}
```

- `status` is `proven`, `failed` or `not-attempted` (the function was not found in the translation). A failed obligation also carries `reason`: the Lean error, which ends in the goal for the spec clause the code breaks.
- An obligation is `proven` only when the whole `lake build` exited 0, the build has no `sorry` and no custom axiom (warnings outside the generated `gen/Expected.lean` count, and every declaration in the proof files is walked for axioms whether an obligation uses it or not), its theorem's statement matches the trusted statement, and its axioms are within `propext`, `Classical.choice` and `Quot.sound`. If any obligation fails to build, every other obligation in the run reports `not certified: the Lean build failed`.
- `runner` is `docker` or `local-unisolated` (WSL and local runners, where the crate's toolchain run shares a machine with the proof workspace).
- `buildConfig.features` lists features by the names the logic crate uses: `--features my_crate/strict` is reported as `strict`. A feature of another crate is refused.
- `verification.sourceSha256` hashes the staged copy Charon reads (the lib-only manifest included), skipping `target/`, `.git/` and `node_modules/`, in path order.
- In Docker mode `toolchains.images` holds the image digests of the translate and check containers.
- `coverage.wrapperLinks` lists each Anchor handler under `--wrappers` (default `<crate>/../anchor`) with the logic functions it calls. These land in `wrapperLintErrors` and make `ok` false:
  - a handler annotated with `// @lean-theorem` that does not reach a logic-crate function through a same-file `apply_*` function;
  - a write to an account field (`ctx.accounts.vault.balance = 0`) in the handler or in a helper it reaches without going through an `apply_*` function (for handlers without an annotation, in the handler body only);
  - arithmetic in the handler or its helpers. Lines that move `lamports` and `require!`/`msg!`/`assert!` lines are exempt from the arithmetic and write checks.
- `verification.kernelReplay` is `{ tool: "leanchecker", ok, modules, exitCode }`, or `null` when the build or audit did not run. See "Kernel replay" below.
- `timings` gives wall-clock milliseconds per stage: `translateMs`, `aeneasMs`, `lakeMs`, `auditMs`, `replayMs` and `totalMs`. A stage that did not run is `null`. Timings vary between runs and are not part of any reproduction check.
- `ok` is true only when every obligation is proven, kernel replay passed and `wrapperLintErrors` is empty.

`--emit-attestation <path>` writes, when `ok` is true, a template for `registry/programs/<programId>.json` in the shape of `registry/program.schema.json` (`schemaVersion` 2): name, repository URL and commit, `proof.method`, `proof.crateDir`, `proof.proofPackagePath` and one `proof.refinements` entry per obligation. The fields that describe the deployed program (`programId`, `cluster`, `repository.subDir`, `repository.programTarget`, `repository.buildConfig.baseImage`) are left `null` for you to fill. Theorem names, counts, digests and axioms are not in it; CI derives those when it reproduces the run. Each refinement is the obligation's `spec` (`family.operation`) and `function` (path inside the crate), which CI passes back to `prove` as `--spec <spec>=<function>` and matches exactly against the reproduced receipt.

## Statement audit and proof-file rules

A `--proofs` file is Lean code that runs inside the build, so the result does not trust it. After `lake build`, `lean/Audit.lean` loads the compiled `Bridge` and `Expected` modules as data (no initializers, no environment extensions) and checks, for each obligation:

- `ProveBridge.<theorem>` is a theorem whose type is structurally equal to `Expected.<theorem>`. `Expected.lean` states the same family macros with `:= by sorry`, imports the specs and the translated crate but never the proof files, and is built before `Bridge`. A proof file that redefines a statement macro (for example so the theorem says `True`) produces a different type and the obligation fails with `the theorem statement differs from the trusted expected statement`.
- its axioms, walked from the kernel declarations, are within the allowed three.
- every declaration in the proof modules (`UserProofs.*`), used by an obligation or not, depends only on the allowed three axioms. An unused `theorem unused : False := by sorry` fails every obligation.

Before anything runs, `prove` also lints every file in the `--proofs` directory, whatever its name or extension, refuses a symlink or subdirectory there, refuses the reserved names `Expected.lean`, `Audit.lean` and `Bridge.lean`, and refuses a file (exit 1) if it uses `macro`, `macro_rules`, `syntax`, `notation`, `infix`/`prefix`/`postfix`, `elab`, `axiom`, `binder_predicate`, `set_option`, `native` in any form (`decide +native`, `native_decide`), `reduceBool`/`reduceNat` (`Lean.ofReduceBool`), the words `IO`, `EIO` and `BaseIO` (`(act : IO Unit).run ()` runs an action from a term `#guard` evaluates), anything containing `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `initialize`, `run_cmd` and friends, `simproc` and friends, `attribute`, any `@[...]` attribute except `step`, `scalar_tac` and `simp` (optionally `local` or `scoped`) (`@[init]` and `@[command_elab]` run code), the quoted-identifier character `«`, `instance` (including `local instance`), `open ... in`, every `#` command (`#guard`, `#eval`, `#check` and the rest), `Lean.Elab`/`Meta`/`Parser`/`Compiler`/`Environment`/`Kernel`, `meta`, a `module` header, or imports anything outside Aeneas, Mathlib, ProveLib, VaultSpecs, ShareMath, UserProofs and the crate's own modules. An import must start its line: `public import`, `private import`, `meta import`, `import all` and an import after a comment on the same line are refused, and so is the word `import` anywhere else, comments included. `open ... in` is refused on one line or split over several, comments between the two included. The lint reads the raw text and never strips comments or strings, since code can hide inside `s!"{...}"` interpolation or after a `'"'` character literal. Each file is read once: the check stage gets a staged copy of the exact bytes linted, never the `--proofs` directory itself. The lint is defence in depth; the statement audit and kernel replay are the guards.

## Kernel replay

`set_option debug.skipKernelTC true` lets a declaration into the environment without the kernel type-checking it, and `#print axioms` reports no axiom for such a declaration, so the axiom audit cannot see it. After the audit, the check stage therefore replays every untrusted module through the toolchain's `leanchecker`: the crate modules (`<Module>.Types`, `<Module>.Funs`, `<Module>.FunsExternal` when present), `Expected`, `Bridge` and every `UserProofs.*` module. `leanchecker M` re-checks only M's own declarations and trusts its imports, so each module is named, one `leanchecker` process per module (several modules in one call segfaulted in testing). Any non-zero exit fails every obligation with `not certified: kernel replay failed on <module>`. ProveLib and the spec libraries are built from the tool's own sources and are not replayed. Replay adds about 3 to 16 seconds per module and peaks at about 2.2 GB, the cost of loading Mathlib and Aeneas.

## Counterexamples

For a failed `stake-pool.*` obligation, the check stage searches for a concrete input where the translated function and the spec disagree, after every verdict (build, audit, kernel replay) is final. Each such obligation in the receipt gains `counterexample`, and the human output prints its `summary` under the obligation:

```json
"counterexample": { "found": true, "tested": 197, "input": "fee=1/2, amt=1", "actual": "Some(0)", "expected": "Some(1)",
                    "summary": "stake_pool_mutants::fee_floor(fee=1/2, amt=1) returned Some(0), spec says Some(1)" }
"counterexample": { "found": false, "tested": 2000, "summary": "no counterexample found in 2000 inputs" }
```

- It tests the statement that was checked: the function returns `ok o` and the values in `o` equal the spec value. A panic counts as a counterexample, because every stake-pool statement says the function never panics.
- Inputs are generic boundary values (0, small primes, powers of two and ten, MAX - 1, MAX), all combinations for up to three arguments, then seeded random draws, 2000 per obligation. A `StakePool` input sets the fields the statement reads; its other fields are 0.
- It runs a second `aeneas -all-computable` translation of the same LLBC in a temporary directory and compiles it there, so the proof workspace is untouched (`src/counterexample.mjs`, `lean/ProveLib/StakePoolCex.lean`).
- Bounds: each Lean process runs under `timeout -k 5` (15 s for the search, 120 s per compile) and `prlimit --as=10GiB` with one thread. `--as` caps address space, not resident memory: Lean reserves about 7.6 GiB of address space just to load Mathlib, and a search peaks at about 2.7 GB RSS. Results printed before a timeout are kept.
- It never changes a status, `ok` or the exit code. Any failure (translation, compile, timeout, bad output) reads `counterexample search unavailable`. Families other than stake-pool, and `author.*` specs, read `counterexample search is not available for this spec` and start no search.
- Limit: a crate whose `StakePool` struct has more than the nine fields the statements use cannot be built by the checker, so its search reads `unavailable`.

## Author specs (`--spec-file`)

```
lean-solana prove <crate-dir> --spec-file spec.lean --spec author.debit=ledger::debit --proofs proofs/
```

For a function no offered family covers, the crate author can supply the statement. The spec file is one Lean file in `namespace CustomSpec` that imports the translated crate (`<Module>.Funs`) and defines one `Prop` per operation: `--spec author.<op>=<rust::path>` binds `CustomSpec.<op>_spec` (dashes become underscores) to that function. Every `author.*` entry needs an explicit `=<rust::path>`. `lean-solana prove scaffold <crate-dir> --fn <rust::path>` writes a starting file with the import, the names and one `True` per result case (see [No-panic and scaffold](#no-panic-and-scaffold)).

The proof is optional. With no `--proofs` file, the bridge unfolds `_root_.CustomSpec.<op>_spec` and runs the shared `prove_refines` script; a goal it cannot close is printed. To supply your own, add a `--proofs` file with `theorem UserProofs.<fn>_refines : CustomSpec.<op>_spec`, where `<fn>` is the function path with `::` replaced by `_`; proof files may `import CustomSpec` only in an author run. Either way the statement the audit compares is the same.

How the file is handled:

- `prove` opens it once (no symlinks, `.lean` only), lints those bytes and hashes them, and stages that copy as `CustomSpec.lean`. Only the staged copy reaches the runner, so changing the file during the run changes nothing.
- The lint is the proof-file lint above plus `sorry` (and `sorryAx`), `admit`, imports of `UserProofs`, `Bridge`, `Expected` or `CustomSpec`, and a 64 KiB cap.
- `Bridge.lean` and `Expected.lean` both state `theorem <fn>_refines : _root_.CustomSpec.<op>_spec`, so a proof file cannot shadow the spec with a declaration of its own, and the statement audit compares them as for any family.
- The audit also walks every `CustomSpec` declaration's axioms (an unused `sorry` in the spec file fails every obligation) and kernel replay covers the `CustomSpec` module.
- A mention check: the audit reports whether the obligation's statement, with `CustomSpec` definitions unfolded, refers to the bound function. A statement that never mentions it fails with `does not mention <fn> (author spec mention check)`. This is only a mention check. A tautology (`... ⦃ _ => True ⦄`) or an impossible precondition (`∀ x, x < 0 → ...`) mentions the function, passes, and is labelled like any other author spec. Read the file to see what was proved.

Runs are all-or-none: `prove` refuses a `--spec` list that mixes `author.*` with Lean Directory specs, `author.*` without `--spec-file`, and `--spec-file` without `author.*`.

The receipt gains a top-level `customSpec: { file, sha256 }`. Each `proven` line says the function "satisfies the author-supplied statement author.<op> in <file> (sha256 <12 hex>)", never "refines", and `trusted` replaces the Lean Directory spec definitions line with "Author-supplied spec file <file> (sha256 ...): written by the crate author, not reviewed by Lean Directory". The human output adds an `author spec` line. In the registry, the attestation names `proof.customSpecPath`, the sealed record carries `prove.customSpec { path, sha256 }`, and the badge is grey: `N fns meet author spec <sha256 first 8> (<mutability>)`. It is never green.

## No-panic and scaffold

```
lean-solana prove <crate-dir> --spec no-panic=escrow::claim[,no-panic=<rust::path>...]
lean-solana prove scaffold <crate-dir> --fn escrow::claim [--out claim_spec.lean]
```

`no-panic=<rust::path>` needs no Lean. `prove` writes the statement itself: `∀ x0 x1, _root_.<crate>.<path> x0 x1 ⦃ _ => _root_.True ⦄`, the function returns on every input. Only the argument count comes from the translated crate, so its argument names cannot shadow the function path; Bridge.lean and Expected.lean state the same generated text and the audit compares them as for any family. The shared `prove_refines` script proves it, or a `--proofs` theorem `UserProofs.<fn>_refines` with the same statement. Before the function, the bridge emits a `prove_helper` lemma (the same statement) for each crate function it calls, callees first; a lemma that proves becomes a `step` spec the caller uses instead of unfolding that function, one that does not is dropped, and if reusing lemmas does not close the proof the script unfolds everything. Loops over a range whose bounds are known are unrolled one iteration at a time; other loops stop the proof. A pass rules out every failure the translation models: a panic, overflow that panics (`+`, `-`, `*` in Rust's checked semantics), an out-of-bounds index, a failed `unwrap` or `expect`, division by zero and an endless loop. An `as` cast truncates and `wrapping_*` operations wrap, as in Rust, so they are not failures. Nothing is said about the value returned. Aeneas models allocation as always succeeding (`Vec::with_capacity(n)` is total there; Rust panics past `isize::MAX` bytes and Solana aborts past its 32 KiB heap), so a function whose translation reaches any `alloc.*` function is proven only on the assumption that every allocation succeeds: the obligation carries `allocates` (each allocating call: `alloc.*` functions other than reads such as `len`, and the Std Vec clone, collect and conversion instances, through crate helpers too; a placeholder entry when a heap type is built some other way), its `proven` line states the assumption and names them, and the CLI prints them under the obligation. An allocation Aeneas erases, such as `Box::new`, is not named; `trusted` says so. Solana's compute budget, call depth and stack size are not modelled either. Generic functions are refused (`no-panic: generic functions ...`), `no-panic` cannot share a run with other specs, and `--emit-attestation` is refused, since a no-panic result is not a registry attestation. The receipt's `proven` line says the function "returns on every input in the translated model", with those limits, and `trusted` drops the Lean Directory spec definitions line and adds the allocation and Solana-runtime lines.

A failing no-panic run prints the goal the script could not close, which is the condition under which the function fails: `⊢ ↑x1 ≤ ↑x0` for an unchecked `balance - amount`. As with any run, one failing theorem fails the shared Lean build, so run a failing function on its own to see the others certified.

`scaffold` reads the function's Rust signature (no toolchain) and writes a spec file: the import (`<CamelCase package name>.Funs`), the Lean path, one name per argument (Lean keywords and the crate's own name get a trailing `_`), and a `match` on `Ok`/`Err` or `some`/`none` with `True` in each arm. As written it is a no-panic statement in author form and proves as is. Replace each `True` with what the function must do. It refuses methods (`self`), argument patterns that are not plain names, an ambiguous function name and an existing output file, and it runs the spec lint on what it writes.

## Sealed functions, stated contracts and tested models

```
lean-solana prove <crate-dir> --spec ... --seal 'crate::sha256::hashv' --assume-returns sha256::hashv \
  --model pubkey::Key::merklize=merklize_safe
```

Some functions cannot be translated (raw pointers, `MaybeUninit`, a hasher behind a build script). Three options let the rest of the crate be proven around them. A result that uses any of them is never reported as plainly proven: its `proven` line ends `, given N stated contracts and M tested models listed under assumptions`, the receipt carries an `assumptions` block, and `trusted` gets one line per contract and per model. `--emit-attestation` is refused with any of them.

- `--seal <pattern>` (repeatable) passes a Charon `--opaque` pattern for one of the crate's own items (`crate::m::f`, `crate::m::_::method`, `crate::m::{impl core::fmt::Display for _}::fmt`). The item is not translated: Aeneas leaves it an `axiom`, so a proof that reaches it fails the audit. `assumptions.sealed` lists every crate item the run left untranslated.
- `--assume-returns <rust::path>[,...]` states a contract for a sealed function: it returns on every input, with no panic and no endless loop, and the same arguments always give the same value. Nothing else about the value is used. A function that reads mutable state (account data behind a `RefCell`, a clock, a counter) can break the second part, so do not state a contract for one. The axiom becomes `opaque F.ret : args → R` and `def F := fun xs => ok (F.ret xs)`. An `opaque` adds no axiom; Lean admits it only once `R` is shown inhabited, and `prove` derives that from the crate's types, so a contract over a type with no values fails the build instead of proving anything. Only a sealed function of the crate can carry a contract, and never the function being proven, a `--model` function or its model.
- `--model <rust::path>=<name>` (repeatable) proves a function through a safe stand-in written beside it (same impl or module, same arguments). The function must be at file level or directly in `impl <Type>` as its path says, with the model in the same block, and neither may sit behind a `#[cfg]`. The crate's own tests whose names contain the model's name run first, one `cargo test --offline --lib` per model, on a fresh copy of the unchanged source in a stage of their own (a separate container under Docker), and at least one must pass. Only then is the original's body replaced by a call to the model, in a copy Charon alone reads; `sourceSha256` is still the hash of the unchanged source. The test is evidence that the two agree on the inputs it tries, never a proof that they agree on every input, and the receipt names it. Running them executes crate code, so on a WSL or local runner `--model` is refused unless you pass `--allow-host-tests`; the receipt then says the tests ran unisolated and could have changed the toolchain the later stages used.

The [winterwallet](https://github.com/blueshift-gg/winterwallet) verify path is the worked example: two hash functions sealed with contracts, the two `MaybeUninit` functions proven through safe models, and the generic-`N` loops proven by hand with `loop.spec_decr_nat` in a `--proofs` file.

## Crate refusals

`prove` refuses a crate (exit 1) that holds any `.llbc`, `.ullbc`, `.lean` or `.olean` file or a `.cargo/` directory (a cargo config can set a rustc wrapper or linker), and any `rust-toolchain` or `rust-toolchain.toml` file (one can point rustup at a cargo shipped in the crate). The translate stage also pins the toolchain itself before it enters the crate copy: it sets `RUSTUP_TOOLCHAIN` to Charon's pinned channel (`charon toolchain-version`), fixes `RUSTUP_HOME` and `CARGO_HOME` to the setup defaults, unsets `CHARON_TOOLCHAIN_IS_IN_PATH`, and calls cargo by the absolute path from `charon toolchain-path`. Charon's own cargo calls go through `rustup run <pinned channel>`. Before Charon starts, the translate stage runs `cargo metadata --format-version 1 --offline --all-features` over the whole resolved graph and refuses the run if any package in it has a build script (`custom-build` target, however the manifest declares it) or a proc macro, naming the package. Registry packages are refused too unless listed in `BUILD_SCRIPT_ALLOW` (`src/runner.mjs`), which is empty. Dependencies without either are allowed, but must already be present offline: a path dependency is staged with the crate (see "Workspaces and path dependencies" below), and a registry dependency must be in the runner's cargo cache (the Docker translate container has no network). When translation fails because Cargo could not resolve a dependency offline, the failure reason says so. Charon writes to one exact file name (`<crate_name>.llbc`, which also names the Lean module, `my_crate` becoming `MyCrate`) in a fresh empty directory, and only that file reaches the check stage, so a file planted in the crate cannot stand in for the translation. The check stage deletes earlier runs' crate, proof, `Bridge` and `Expected` build outputs from the warm workspace before it builds, so an import cannot pick up a stale module. On the WSL and local runners `prove` also hashes the ProveLib and spec sources before and after translation and stops with exit 2 if they changed.

## Workspaces and path dependencies

Point `prove` at the logic crate, also when it is a member of a Cargo workspace (`lean-solana prove crates/logic --spec ...`). `prove` finds the workspace root the way Cargo does (the nearest ancestor `Cargo.toml` with `[workspace]`, or `package.workspace`; a crate in the workspace's `exclude` list is treated as standalone). It then stages the logic crate and every crate it reaches through path dependencies, each at its path relative to the workspace root. The staged root `Cargo.toml` lists only the staged crates as `members` and drops `default-members` and `exclude`. When the root has no package of its own, the staged copy keeps only its `[workspace*]`, `[profile*]`, `[patch*]` and `[replace]` tables, so `version.workspace = true` and `[workspace.dependencies]` still resolve. A root `Cargo.lock` is staged too. Other members (the Anchor program, for example) are not staged, so their registry dependencies never enter the offline build. A crate outside any workspace is staged exactly as before: same files, same `sourceSha256`.

Charon runs from the logic crate's directory inside the staged workspace. It is given `--include <crate>` for each staged path dependency, so their functions are translated into the crate's `Funs.lean` and are proved with it. Without this they would be opaque axioms, which the audit refuses. `verification.sourceSha256` hashes the whole staged tree: the workspace manifest and every staged crate. `buildConfig.stagedCrates` lists each staged crate's name and path; the logic crate comes first.

`prove` refuses (exit 1, before anything compiles):

| Refused | Why |
|---|---|
| A non-empty `[features]` table in a staged path dependency | The deployed program, or another crate in its build, could enable a feature of that crate that the proof build does not. Only the logic crate's features are pinned, by `--features` and the registry's comparison. |
| An `optional = true` dependency in a staged path dependency | An optional dependency is an implicit feature, with the same problem. |
| Any `[target]` or `[target.*]` table in a staged manifest, dotted keys included | Host and SBF builds would select different dependencies. |
| `cargo-features` (other than an empty list), or a `[profile.*]` key other than `overflow-checks = true`, `debug-assertions = true`, `opt-level`, `lto`, `codegen-units`, `incremental`, `strip`, `debug` and `split-debuginfo` | Charon builds the dev profile and `cargo build-sbf` builds release; a profile setting such as `overflow-checks = false` or an unstable `profile-rustflags` would make the deployed code differ from the proved code. |
| A `.cargo/config`, `.cargo/config.toml`, `rust-toolchain` or `rust-toolchain.toml` anywhere in the workspace, or in any directory above the workspace root (or the crate, without a workspace) up to the filesystem root | Cargo and rustup read them from every parent of the build directory, so they could give the deployed build flags, a rustc wrapper or a toolchain the proof build (a fresh copy of the staged crates) never sees. `$CARGO_HOME/config.toml` is machine configuration and out of scope, like `RUSTFLAGS`. |
| A path entry under `[patch]` or `[replace]` | It swaps in code from outside the staged dependency walk. |
| A path `dev-dependency`, direct or through `workspace = true` | Cargo resolves dev-dependencies during `cargo metadata`, so the crate would have to be staged, and it can switch on features of shared dependencies. |
| A path dependency outside the workspace root (or, without a workspace, outside the crate directory) | It would have to be staged from outside the tree being hashed. |
| A symlink in a staged crate | It can point at any file on the machine. |
| `x.workspace = true` with no `x` in `[workspace.dependencies]` | The manifest is broken. |
| A multi-line inline table in a dependency table | The manifest reader is a line scan. |
| A multi-line string, a quoted key (`"optional" = true`), or any key before the first table header (`features.x = []`, `dependencies = { ... }`) | The line scan could read the key under the wrong table, or miss it. |
| Any `optional` dependency in a staged crate other than the logic crate, path or registry | Cargo makes it an implicit feature the deployed program could turn on. |
| A `path` in `[lib]`, `[[bin]]`, `[[example]]`, `[[test]]` or `[[bench]]` that is not a `.rs` file under `src/` | The compiler would read a file the cfg scan is not built for. |
| A `.llbc`, `.ullbc`, `.lean`, `.olean`, `.cargo/` or `rust-toolchain(.toml)` in any staged crate, or `.cargo`/`rust-toolchain*` at the workspace root | Same reasons as for a single crate. A root cargo config can also set `--cfg` flags for the real build. |
| A disallowed `cfg`, build-environment macro, `#[path]` or include path in a staged file (next section) | The proof build and the deployed build would compile different code. |

### cfg and include

Every `.rs` file in every staged crate is scanned as raw text. Comments and strings are not stripped, because a lexing mistake would hide code from the scan. Every occurrence of the word `cfg` or `cfg_attr` must be `cfg(<p>)`, `cfg!(<p>)` or `cfg_attr(<p>, ...)`. Occurrences nested inside a `cfg_attr` are read on their own. `<p>` may only use `feature = "<name>"` (features are recorded in the receipt), `test` (false in both builds), and `all`, `any` and `not` of those. `test` under `not` is refused. Everything else is refused: `target_os`, `target_arch`, `target_pointer_width`, `unix`, `windows`, `debug_assertions` and the rest. The word `include` is refused anywhere in a `.rs` file, because `include!` loads source the scan never sees and a macro or `use` alias could call it by name. `env!`, `option_env!` and `file!` are refused as macro calls (the name followed by `!`, or by a comment that could sit before the `!`): they read the build environment or the path rustc was given, so a constant could differ between the proof build and `cargo build-sbf`. A `use` that names `env`, `option_env`, `file`, `include_str` or `include_bytes` is refused (an alias would hide the call), and so is a macro call through a metavariable (`$name!`), which could receive `env`. `env` and `file` as ordinary names are fine. `line!`, `column!` and `module_path!` are the same in both builds. `include_str!` and `include_bytes!` must take one literal relative path to a staged file of the same crate; an absolute path, a path that climbs out of the crate or a computed path is refused, and the staged copy holds the included file, so both builds read the same bytes. `path = "..."` is refused, because `#[path = "..."]` (also inside `cfg_attr`) loads a module file of any name; `let path = ...` passes. Inside a file-level `#[cfg(test)] mod name { ... }` (compiled in neither build) the macro, include and path rules are skipped. Its braces are found by a small lexer for comments, strings and character literals; if the lexer cannot finish, or the file's braces do not balance, nothing counts as test-only. Every other staged file is scanned for `cfg` only, whatever its extension; `Cargo.toml`, `Cargo.lock`, `.md` files and README, LICENSE, NOTICE, COPYING, AUTHORS and CHANGELOG files are skipped. Each staged file is read once, and those bytes are scanned, hashed and staged. The cost: a comment that uses the word `cfg` or `include` in another form is refused too. Reword it.

### Known limits

- A path dependency whose `[lib] name` differs from its package name is given to Charon under the package name, so its functions stay axioms and the run fails closed.
- Registry dependencies are not scanned for `cfg`.
- Charon builds the dev profile and `cargo build-sbf` builds release. With the default release profile, overflow checks are off: plain `+`, `-` and `*` wrap in the deployed program where the translated code fails, and `debug_assert!` is compiled out of the deployed program but kept in the proof. A proof that a function never fails is unaffected. Where an obligation allows a failure, a debug assertion or an overflow can count as that failure while the deployed program returns a wrapped or unchecked result. Set `overflow-checks = true` in the program's release profile and keep `debug_assert!` out of proved code.
- Sibling crates with no common workspace are refused; put them in one workspace.

## Runners

`prove` picks the first ready runner: `wsl` then `docker` on Windows, `local` then `docker` elsewhere. Force one with `--runner` or `LEANSVM_PROVE_RUNNER`. `LEANSVM_PROVE_WSL_DISTRO` picks the distro (default `Ubuntu`); `LEANSVM_PROVE_IMAGE` picks the image (default `leansvm-prove:bdd300b`, or the pinned GHCR digest once one is published, see "Prebuilt image").

The WSL and local runners share one warm workspace, `~/.leansvm-prove/ws`. Each translate and check stage takes an exclusive `flock` on `~/.leansvm-prove/ws.lock` first and waits up to an hour for it, so two runs on one machine take turns stage by stage. The kernel releases the lock when its holder exits, even if it is killed. Docker runs take no lock; each container has its own workspace.

`prove doctor` lists the runners, says whether a prebuilt image is pinned, and prints a `memory:` line with the memory available to the runner it will use (`MemAvailable` inside WSL or the local Linux host, free host memory for Docker). Below 3 GiB it adds a warning: the stake-pool case study peaked at 3.1 GB in a 4 GB WSL. The warning does not change the exit code.

## Prebuilt image

`src/runner.mjs` has one constant, `PREBUILT_IMAGE_DIGEST`. It holds `sha256:4d7cc65964bec47a6120a5a02a3e34c0e063b7bc6d9546afa998b0b303281559`, published on 5 Dec 2026, so the default image is `ghcr.io/kaylum54/leansvm-prove@sha256:4d7cc65964bec47a6120a5a02a3e34c0e063b7bc6d9546afa998b0b303281559`. `setup --runner docker` pulls it (about 4.4 GB compressed, 19.6 GB on disk), and the receipt's `toolchains.images` records that digest reference. `setup --runner docker --image <ref>` pulls any image you trust; it is tagged as the default only while the default is a plain tag, since Docker cannot tag to a digest, otherwise set `LEANSVM_PROVE_IMAGE=<ref>`. To use a local build with a pinned default, run `docker build` and set `LEANSVM_PROVE_IMAGE=leansvm-prove:bdd300b`.

Publishing is manual (`.github/workflows/publish-prove-image.yml`, `workflow_dispatch` only): it builds the Dockerfile, prints the `ubuntu:24.04` base digest, smoke-tests the image with `--network none`, pushes it to GHCR and prints the line to paste. For a new image the maintainer runs the workflow, pastes the digest into `PREBUILT_IMAGE_DIGEST` and updates the base digest in `Dockerfile.aeneas`. The GHCR package is already public. CI (`prove.yml`) keeps building the Dockerfile and sets `LEANSVM_PROVE_IMAGE` to that local build, so Dockerfile changes are always the ones tested.

There is no prebuilt WSL bundle. It would ship about 16 GB of host-specific binaries without adding isolation; on Windows, Docker Desktop with the pulled image is the fast and isolated route.

The toolchain lives in `~/.leansvm-prove` (in the image: `/opt/leansvm-prove`) and is installed by `docker/install.sh`, which `prove setup` runs and `docker/Dockerfile.aeneas` bakes in. Pins: Charon `c15e066e00d7e4968a743d5095aa8e14e5a7c530`, Aeneas `nightly-2026.12.03-bdd300b`, Lean `v4.36.0`, Mathlib `v4.36.0`.

Cold setup takes about 41 minutes and 16 GB of disk, mostly the Mathlib clone, the Charon build and Charon's one-time `miri` sysroot for `core`. A warm run takes about 27 seconds per crate plus a few seconds per obligation; the six vault-specs obligations take about 60 to 105 seconds on a 16 GB laptop through WSL.

## Docker mode: two containers

Charon runs `cargo`, which runs the crate's build scripts and proc macros. For untrusted crates, Docker mode splits the work:

1. **Translate container.** `docker run --network none`, mounts only a staged copy of the crate (read-only) and an empty output directory. Runs the `cargo metadata` refusal check, then `charon cargo --preset=aeneas --dest-file <fresh dir>/<crate_name>.llbc` with the requested feature flags, and copies that one file out. It never sees the proof workspace, the spec sources or the prove package.
2. **Check container.** `docker run --network none`, mounts the LLBC directory, the prove package, the spec sources and any `--proofs` directory, all read-only. Runs Aeneas, fills the std-function models, writes `Expected.lean` and `Bridge.lean`, runs `lake build` and the statement and axiom audit. The crate's code does not run here, so it cannot change the audit.

Both containers start from the same pinned image and both digests are written to `toolchains.images`. The WSL and local runners run the same two stages as separate processes in one Linux environment, without that isolation, and the receipt says `runner: "local-unisolated"`; use Docker for crates you did not write. CI (`.github/workflows/prove.yml`) runs in Docker mode.

## Trust boundary

A `proven` obligation means the Lean kernel accepted a theorem that the Aeneas translation of your function refines the spec. You still trust:

- Charon's and Aeneas's translation of Rust semantics, and Aeneas's Lean models of the standard library;
- the models `prove` supplies for std functions Aeneas leaves opaque (listed in `trusted` when used: `TryFrom<uN>::try_from`, Option `?`, `Result::ok`);
- the spec definitions in `packages/vault-specs`, `packages/share-math` and `packages/amm-math`;
- for a spec with a precondition (`amm-cp.swap-base-input`), that callers stay inside it;
- that the program you deploy calls these functions and builds them with the same features. The Anchor handler around the logic is not proved; the wrapper lint is text-level and shows which handlers call which functions, and flags annotated handlers that bypass the logic crate and handlers that compute amounts or write account fields themselves.

## Annotation audit

`lean-solana audit-annotations <dir>` checks every `// @lean-theorem <name>` comment in the Rust files under `<dir>` against the theorems declared in `packages/vault-specs/VaultSpecs` and `packages/share-math/ShareMath`. It exits 1 if any name does not resolve or there are no annotations. It checks comments, not code.

## Layout

- `src/specs.mjs`: offered specs and `--spec` parsing.
- `src/discover.mjs`: crate discovery and refusals, source hash, lib-only staging, feature resolution.
- `src/runner.mjs`: WSL, local and Docker commands.
- `src/check-stage.mjs`: runs in Linux; Aeneas, `Expected.lean` and `Bridge.lean`, `lake build`, audit.
- `src/bridge.mjs`: text generation for `Bridge.lean`, `Expected.lean`, `FunsExternal.lean` and the lakefile; `lake` and audit output parsing; the proof-file lint.
- `src/lint.mjs`: wrapper lint. `src/audit-annotations.mjs`: annotation audit.
- `lean/Audit.lean`: statement and axiom audit. `lean/ProveLib/`: the family statements and proof scripts.
- `docker/`: `install.sh` and `Dockerfile.aeneas`.

## Tests

```
node --test "packages/prove/test/*.test.mjs"                          # unit + recorded fixtures
LEANSVM_PROVE_LIVE=1 node --test --test-concurrency=1 "packages/prove/test/*.test.mjs"   # real pipeline
```
