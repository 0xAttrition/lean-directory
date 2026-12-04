# Submitting a program attestation

A program attestation links a deployed Solana program to plain-Rust logic functions that `lean-solana prove` checks against a Lean Directory spec. You submit the inputs. CI builds your program, reruns the proofs, and writes the results. Nothing you type is shown as a result.

## What the check covers

`lean-solana prove` translates plain-Rust logic functions (no Anchor macros, no CPI) with Charon and Aeneas, then checks in the Lean 4 kernel that each function refines the spec you name, such as `token-vault.withdraw` or `share-math.deposit`. It does not check Anchor account handling, Borsh decoding, CPI calls, the sBPF compiler, or that your handlers call the checked functions with the right arguments. Keep the logic in a separate crate and call it from your handlers.

## How to submit

1. Put the logic you want checked in a plain-Rust crate in your repository and make `lean-solana prove <crateDir> --spec <spec>` pass locally. With `--emit-attestation <path>` it also writes the file below with the deployed-program fields left `null` for you to fill.
2. Deploy the program built with `solana-verify build` from the commit you will attest, using an image listed in `registry/solana-verify-images.mjs`. CI repeats exactly that build, so every setting that changes the binary (features included) must appear in `buildConfig`.
3. Add `registry/programs/<programId>.json` in a pull request:

```json
{
  "schemaVersion": 2,
  "programId": "<base58 program ID>",
  "cluster": "mainnet-beta",
  "name": "Example Vault",
  "repository": {
    "url": "https://github.com/org/repo",
    "commit": "<40-character commit SHA>",
    "subDir": ".",
    "programTarget": "example_vault",
    "buildConfig": {
      "baseImage": "solanafoundation/solana-verifiable-build@sha256:<digest listed in registry/solana-verify-images.mjs>",
      "cargoArgs": ["--features", "mainnet"]
    }
  },
  "proof": {
    "method": "aeneas-core-extract",
    "crateDir": "crates/vault-core",
    "refinements": [
      { "function": "token_vault::withdraw", "spec": "token-vault.withdraw" },
      { "function": "token_vault::deposit", "spec": "token-vault.deposit" }
    ]
  },
  "coverage": { "outOfScope": ["Anchor account validation", "CPI dispatch"] }
}
```

Field notes:
- `url` is the bare GitHub URL. `commit` is lowercase hex.
- `subDir` is the directory mounted into the build (the `solana-verify build` mount directory); `programTarget` is `--library-name`. `buildConfig.arch` is optional (`v0` to `v3`). `proof.crateDir` must be inside `subDir`, because the build only sees that directory.
- `baseImage` must be one of the solana-verify images listed in `registry/solana-verify-images.mjs` (solana-verify 0.6.0's own image map). Any other image is rejected, even when pinned by digest. Adding an image is a separate maintainer-reviewed change.
- `cargoArgs` accepts only `--features <comma-separated features>`, `--no-default-features` and `--locked`, each at most once. Everything else is rejected, `--offline` included. These flags go to the program build only. The features the logic crate is compiled with are not taken from them: CI asks cargo, inside the build container, which features the program build enables on the logic crate (through these flags and through every manifest, for the sbf target), passes exactly that set to `lean-solana prove` with default features off, and seals the record only if the prove receipt reports `buildConfig.features` equal to that set and `defaultFeatures: false`.
- CI refuses a logic crate for which `cargo metadata --no-deps`, run in the build container on your source, reports a target of kind `custom-build`. That covers a `build.rs` file and a `build` key in any TOML form, as cargo itself reads them. The logic crate must also be a workspace member (path dependencies inside the workspace are members automatically). CI also refuses any committed file named `.cargo/config` or `.cargo/config.toml`. Build scripts of the program and of other crates are not refused (see Limits).
- `cargo build-sbf` builds with the release profile, and the prover does not see profile settings, so the workspace root `Cargo.toml` must keep the release build close to what the proof models. CI parses that file with Python's `tomllib`. `[profile.release]` itself must set `overflow-checks = true`, because Aeneas models arithmetic overflow as failure and a wrapping build would diverge from the proof. The Anchor template already sets it. `debug-assertions` in `[profile.release]` must be absent or `false`. Package overrides in the release profile are refused: any `[profile.release.package.<spec>]` table, `"*"` included, whatever keys it holds. CI also refuses a `rustflags` key under any `[profile.*]` table and a `cargo-features` line that lists `profile-rustflags`. No `CARGO_PROFILE_*` or rustflags environment variable reaches the build: the runner's environment is not passed into the container, and CI refuses an image whose own environment sets one. Any of these refuses the record before dependencies are fetched.
- Submodules are not fetched, and symlinks in your repository are checked out as plain files. Files that are not committed at `commit` are not present.
- `refinements` pairs each Rust function with the spec it must refine. `spec` is one operation slug, `family.operation` (`token-vault.withdraw`, `fee-split.split`, `share-math.redeem`); family names such as `vault-specs` are not accepted here. `function` is the path inside the logic crate, without the crate name: `token_vault::withdraw`, or `deposit` for a function at the crate root. CI runs `lean-solana prove` with `--spec <spec>=<function>` for each pair, and both must equal the receipt's obligation exactly. CI seals a record only when the prove run reports every pair as a `proven` obligation with a named theorem; a `failed` or `not-attempted` obligation blocks the record.
- The schema rejects result fields such as `theoremCount`, `theorem`, `axioms`, `sourceSha256`, `executableHash`, `deployment` and `reproduceCmd`, plus any field it does not list.

## What CI does

`.github/workflows/verify-programs.yml` runs on `pull_request_target` for PRs that touch `registry/programs/`, and weekly on `main`:

1. Takes every script, the schema, the image allowlist and the `lean-solana` CLI from the base branch. Your PR's files are checked out separately and read only as JSON, through a reader anchored to the checkout root that rejects a symlink in any path component (the checkout root, `registry/`, `registry/programs/`, `records/` and each file) and any non-regular file, fails on any read error other than a missing data directory, and limits file size (64 KiB), total size, file count and nesting depth. A PR cannot change the verifier for its own run. The token is read-only and no secrets are used.
2. Validates every attestation and committed record.
3. Fetches your repository twice with git into two fresh directories: depth 1, no hooks, no system or global git config, symlinks checked out as plain files, no submodules, one protocol. Each copy must be at your commit. Commands that touch your source get a minimal environment with no runner token.
4. Builds the program from the first copy by running solana-verify 0.6.0's own build sequence (`src/main.rs` lines 1050-1181 at `64a7fd4`) with the same image, the same container working directory, the same `rustup` toolchain and the same `cargo build-sbf` arguments. Two things differ. The source is mounted read-only with a separate writable volume at `target/`, so any write into the mounted source fails, including from a build script. The container starts on the default Docker network. While it is connected, CI runs `rustup show active-toolchain` and `cargo metadata --no-deps --offline` in it, then parses the workspace root `Cargo.toml` on the host for the release profile checks, then runs `cargo fetch --locked`. It then disconnects the container from the network, and `rustup toolchain list`, `cargo tree` and `cargo build-sbf` run offline, so build scripts and the compiler have no network. A build that relies on writing into its source, or on network access during the build, fails here and seals nothing. The read-only mount does not stop a build script from writing to the container's own filesystem, such as dependency sources in cargo home or the output volume. CI hashes the `.so` with solana-verify's rule (trailing zero bytes trimmed, then SHA-256). Cargo runs only inside the container.
5. Before the build, in the same container with the network already off, runs `cargo tree` for the program on the sbf target to read the features cargo enables on the logic crate. `cargo tree` runs no build scripts.
6. Checks that the second copy is still exactly your commit (no changed, extra or ignored files), then runs `lean-solana prove` on `crateDir` in that copy with `--no-default-features --features <the resolved set>`. (Until the `prove` command ships, this step fails and every attestation stays `self-attested`.)
7. Reads the live ProgramData, hashes the deployed bytes itself, and requires that hash to equal the CI build hash.
8. Seals one record with the build config and hash, the deployment slot it saw, the function, spec and theorem for each proven refinement, the resolved logic crate features, the axioms (only `propext`, `Quot.sound`, `Classical.choice`), the source digest, and the run URL.
9. A maintainer copies the record from the artifact to `registry/programs/records/<programId>.json`. The PR that adds it reruns everything and fails if the committed record's input, build, deployment or prove sections differ from the fresh run. Run id, run URL, time and verifier commit are expected to differ and are not compared.

## Limits of the check

- Source-to-proof equivalence is checked, not proven. CI ties the proof to the build through the same commit, a read-only source mount, the same resolved feature set, and the refusals above. It does not prove that the compiled logic crate is the code the prover extracted. Build scripts and proc macros of the program and of dependencies run inside the build container as part of the build, as they do in OtterSec's verified builds, and a proc macro used by the logic crate could expand differently in the build than in the prover. Treat them as part of the source under review.
- Dependency sources live in the container's cargo home, which is writable, so a build script can change a dependency's code before it is compiled. Logic that depends on other crates is only as checked as those crates.
- The build container is on the network from its start until the network is disconnected after `cargo fetch` (step 4). Before that point it runs only `rustup show active-toolchain`, `cargo metadata --offline` and `cargo fetch`, none of which runs a build script. It has no runner token and sees only the build copy (read-only) and its output volume.
- The build needs the image to already contain the platform-tools toolchain that `cargo build-sbf` links into `rustup`, because the network is off by then. If it does not, the build fails and nothing is sealed.
- `lean-solana prove` must itself keep untrusted compilation and the Lean kernel check in separate containers. That is ticket T2-E's contract.

## What each status means

`GET /v1/programs/<programId>` and the badge decide green from our own evidence only: the CI record and our own hash and deploy slot of the live program. OtterSec's verification status and the on-chain Otter Verify record are shown as supporting information and never raise a status.

| Status | Meaning | Badge |
|---|---|---|
| `build-verified, proofs-at-commit` | The deployed bytes hash to the CI build of your commit and config, the program has not been redeployed since that CI run, and the same run reproduced every refinement. | Green when the program is immutable. Amber right side when it is upgradeable. |
| `stale-proof` | The program was redeployed (new deploy slot or ProgramData account) after the CI run. | Amber |
| `hash-unchecked` | We could not hash the deployed bytes (a loader other than the upgradeable loader, or above the size cap). | Grey |
| `unverified-bytecode` | Reproduced proofs exist but the deployed bytes differ from the CI build. | Red |
| `self-attested` | You submitted an attestation and CI has not reproduced it. | Grey |
| `verified-build-only` | No attestation; OtterSec reports a verified build. | Grey |
| `unverified` | No attestation and no OtterSec verified build. | Grey |
| `provider-unavailable` | On a fresh lookup, OtterSec or the RPC check did not answer. On a cached answer, the ProgramData header could not be re-read from the RPC. Never cached. | Grey |

Every response shows the upgrade authority. An upgradeable program can change after any check; the badge says so.

## Freshness

A green answer is cached at the edge for up to 300 seconds, but every request revalidates it first by re-reading the 45-byte ProgramData header: any change of deploy slot or upgrade authority recomputes the status, and a failed read answers `provider-unavailable`. Revalidation does not call OtterSec, so an OtterSec-only outage keeps the cached status; OtterSec never raises a status, so it cannot make a cached answer greener. Every loader instruction that changes program bytes sets a new deploy slot, so an unchanged header means unchanged bytes. Proof-bearing responses carry `cache-control: no-cache`; caches outside our edge that ignore that header are outside this guarantee.

## Embedding the badge

```markdown
![lean.directory](https://lean.directory/v1/programs/<programId>/badge.svg)
```

Add `?theme=light` for light backgrounds. The badge names the scope it checked. It does not say a program is audited or safe.
