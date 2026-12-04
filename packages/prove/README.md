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
  "buildConfig": { "crateType": "lib", "features": [], "defaultFeatures": true },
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
  "trusted": ["rustc MIR, Charon LLBC extraction, Aeneas LLBC-to-Lean translation, and Aeneas Std scalar library", "…",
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
- `ok` is true only when every obligation is proven and `wrapperLintErrors` is empty.

`--emit-attestation <path>` writes, when `ok` is true, a template for `registry/programs/<programId>.json` in the shape of `registry/program.schema.json` (`schemaVersion` 2): name, repository URL and commit, `proof.method`, `proof.crateDir`, `proof.proofPackagePath` and one `proof.refinements` entry per obligation. The fields that describe the deployed program (`programId`, `cluster`, `repository.subDir`, `repository.programTarget`, `repository.buildConfig.baseImage`) are left `null` for you to fill. Theorem names, counts, digests and axioms are not in it; CI derives those when it reproduces the run. Each refinement is the obligation's `spec` (`family.operation`) and `function` (path inside the crate), which CI passes back to `prove` as `--spec <spec>=<function>` and matches exactly against the reproduced receipt.

## Statement audit and proof-file rules

A `--proofs` file is Lean code that runs inside the build, so the result does not trust it. After `lake build`, `lean/Audit.lean` loads the compiled `Bridge` and `Expected` modules as data (no initializers, no environment extensions) and checks, for each obligation:

- `ProveBridge.<theorem>` is a theorem whose type is structurally equal to `Expected.<theorem>`. `Expected.lean` states the same family macros with `:= by sorry`, imports the specs and the translated crate but never the proof files, and is built before `Bridge`. A proof file that redefines a statement macro (for example so the theorem says `True`) produces a different type and the obligation fails with `the theorem statement differs from the trusted expected statement`.
- its axioms, walked from the kernel declarations, are within the allowed three.
- every declaration in the proof modules (`UserProofs.*`), used by an obligation or not, depends only on the allowed three axioms. An unused `theorem unused : False := by sorry` fails every obligation.

Before anything runs, `prove` also lints every file in the `--proofs` directory, whatever its name or extension, refuses the reserved names `Expected.lean`, `Audit.lean` and `Bridge.lean`, and refuses a file (exit 1) if it uses `macro`, `macro_rules`, `syntax`, `notation`, `infix`/`prefix`/`postfix`, `elab`, `axiom`, `set_option`, `native_decide`, `implemented_by`, `extern`, `opaque`, `unsafe`, `partial`, `initialize`, `run_cmd` and friends, `attribute`, `instance` (including `local instance`), `open ... in`, `#eval` and the other `#` commands, `Lean.Elab`/`Meta`/`Parser`/`Compiler`/`Environment`/`Kernel`, or imports anything outside Aeneas, Mathlib, ProveLib, VaultSpecs, ShareMath, UserProofs and the crate's own modules. The lint is defence in depth; the statement audit is the guard. One residual risk rests on the lint alone: `set_option debug.skipKernelTC` would let an ill-typed proof through, and only the `set_option` ban stops it.

## Crate refusals

`prove` refuses a crate (exit 1) that holds any `.llbc`, `.ullbc`, `.lean` or `.olean` file or a `.cargo/` directory (a cargo config can set a rustc wrapper or linker), and any `rust-toolchain` or `rust-toolchain.toml` file (one can point rustup at a cargo shipped in the crate). The translate stage also pins the toolchain itself before it enters the crate copy: it sets `RUSTUP_TOOLCHAIN` to Charon's pinned channel (`charon toolchain-version`), fixes `RUSTUP_HOME` and `CARGO_HOME` to the setup defaults, unsets `CHARON_TOOLCHAIN_IS_IN_PATH`, and calls cargo by the absolute path from `charon toolchain-path`. Charon's own cargo calls go through `rustup run <pinned channel>`. Before Charon starts, the translate stage runs `cargo metadata --format-version 1 --offline --all-features` over the whole resolved graph and refuses the run if any package in it has a build script (`custom-build` target, however the manifest declares it) or a proc macro, naming the package. Registry packages are refused too unless listed in `BUILD_SCRIPT_ALLOW` (`src/runner.mjs`), which is empty. Dependencies without either are allowed, but must already be present offline: a path dependency has to sit inside the crate directory, since only that directory is staged, and a registry dependency must be in the runner's cargo cache (the Docker translate container has no network). Charon writes to one exact file name (`<crate_name>.llbc`, which also names the Lean module, `my_crate` becoming `MyCrate`) in a fresh empty directory, and only that file reaches the check stage, so a file planted in the crate cannot stand in for the translation. The check stage deletes earlier runs' crate, proof, `Bridge` and `Expected` build outputs from the warm workspace before it builds, so an import cannot pick up a stale module. On the WSL and local runners `prove` also hashes the ProveLib and spec sources before and after translation and stops with exit 2 if they changed.

## Runners

`prove` picks the first ready runner: `wsl` then `docker` on Windows, `local` then `docker` elsewhere. Force one with `--runner` or `LEANSVM_PROVE_RUNNER`. `LEANSVM_PROVE_WSL_DISTRO` picks the distro (default `Ubuntu`); `LEANSVM_PROVE_IMAGE` picks the image (default `leansvm-prove:bdd300b`).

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
node --test packages/prove/test/prove.test.mjs                          # unit + recorded fixtures
LEANSVM_PROVE_LIVE=1 node --test --test-concurrency=1 packages/prove/test/prove.test.mjs   # real pipeline
```
