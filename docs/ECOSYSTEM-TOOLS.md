# Lean Directory Tool Catalog (Core + Ecosystem)

This page describes the Core libraries and a snapshot of the first 12 ecosystem listings (3 Dec 2026). The live list is `GET https://lean.directory/v1/tools?tier=ecosystem` (36 entries on 15 Dec 2026). To add a tool, see [registry/CONTRIBUTING-TOOL.md](../registry/CONTRIBUTING-TOOL.md).

Every tool below is served by `GET /v1/tools`. **Core** packages live in this repo and are built and axiom-checked with `#print axioms` each time `npm run build:registry` runs. **Ecosystem** entries are external GitHub projects listed in `registry/ecosystem.json`. They are indexed, not audited here.

## 1. Core (`tier: "core"`)

All eight Core libraries build on `leanprover/lean4:v4.36.0` with no Mathlib dependency, no `sorry` and no custom axioms. Source SHA-256 digests and the axiom list are served at `/v1/tools/<slug>/verify`.

| Slug | Package | Category | What It Proves | Docs |
|---|---|---|---|---|
| `svm-model` | `@leansvm/svm-model` | `svm-model` | Solana account model, exact rent-exemption formula (`0B = 890,880`, `82B = 1,461,600`), owner-checked debit/write (the model also requires a signer), readonly/executable immutability, a CPI privilege filter (its theorems restate the filter), and multi-ix lamport conservation over a list of accounts | [`packages/svm-model/README.md`](../packages/svm-model/README.md) |
| `borsh-lean` | `@leansvm/borsh-lean` | `serialization` | Formal Borsh little-endian `u8/u16/u32/u64/Bool` roundtrip bijectivity, SPL `COption<Pubkey>` (36-byte) encoding proofs, an 8-byte prefix check against a caller-supplied discriminator (no hashing), and length-prefixed `BorshVec` bounds | [`packages/borsh-lean/README.md`](../packages/borsh-lean/README.md) |
| `mint-proof` | `@leansvm/mint-proof` | `token` | Live SPL Token Mint (82B), Token-2022 TLV dangerous extensions (Permanent Delegate 35/12, Transfer Fee 1, Default Account State 6, Transfer Hook 14), pump.fun bonding curves, and FeeSharingConfig proofs | [`packages/mint-proof/README.md`](../packages/mint-proof/README.md) |
| `vault-specs` | `@leansvm/vault-specs` | `vault` | TokenVault, FeeSplitter, Escrow, TimeLockVault, and multi-step `List VaultAction` trace induction paired with annotated Anchor templates (`// @lean-theorem`) and 6 exploit mutations that the kernel rejects inside the named theorems | [`packages/vault-specs/README.md`](../packages/vault-specs/README.md) |
| `agent-guard` | `@leansvm/agent-guard` | `agent` | Lamport split conservation, bps bounds, slippage guard, payout leases, 890,880 rent-floor tx policy, reconciliation, Solana wire format and a pre-sign transaction firewall over top-level instructions, plus a static JS/TS money-bug scanner | [`packages/agent-guard/README.md`](../packages/agent-guard/README.md) |
| `share-math` | `@leansvm/share-math` | `vault` | Virtual-offset vault share maths: rounding favours the vault on all four operations, share price never falls over any trace, zero-share deposits are rejected, and a single-victim first-depositor attack is unprofitable | [`packages/share-math/README.md`](../packages/share-math/README.md) |
| `amm-math` | `@leansvm/amm-math` | `defi` | Constant-product and CLMM maths pinned to Raydium CP-Swap and CLMM commits: k never decreases, swap, LP and CLMM step rounding favour the pool, checked arithmetic matches the spec, tick prices are bounded | [`packages/amm-math/README.md`](../packages/amm-math/README.md) |
| `qday-verdicts` | `@leansvm/qday-verdicts` | `agent` | The verdict rule of qday: never SAFE or INDIRECT when an on-curve route can take funds | [`packages/qday-verdicts/README.md`](../packages/qday-verdicts/README.md) |

---

## 2. Ecosystem index (`tier: "ecosystem"`)

The repositories below were indexed on 2026-12-03 (`github.indexedAt` in `registry/ecosystem.json`). License, toolchain and star figures are copied from that snapshot and will drift. They are served at `/v1/tools?tier=ecosystem` with `verification.status: "indexed-external"`. Clone a project and run `lake build` to audit it yourself.

### Solana Runtime & Clients
- **`solanalib`** ([`solana-foundation/leanprover-solanalib`](https://github.com/solana-foundation/leanprover-solanalib)): Apache-2.0 · `lean4:v4.34.0`. Lean 4 toolbox, published under the `solana-foundation` GitHub organization, modeling Solana runtime concepts and SDK primitives.
- **`qedsvm`** ([`QEDGen/qedsvm`](https://github.com/QEDGen/qedsvm)): MIT · `lean4:v4.30.0` · 21 stars. Lean 4 reference model of the SVM for executing and verifying compiled sBPF `.so` binaries.
- **`lean-solana-client`** ([`Lean-Client/lean-Solana-client`](https://github.com/Lean-Client/lean-Solana-client), was `MidTermDev`): MIT · `lean4:v4.36.0` · 20 stars. Open-source Solana validator client and gossip node written in Lean 4 with compile-time bounds safety.
- **`lean-solana-kit`** ([`Lean-Client/lean-solana-kit`](https://github.com/Lean-Client/lean-solana-kit), was `MidTermDev`): Apache-2.0 · `lean4:v4.36.0` · 0 stars. Write Solana programs in Lean, compile them to sBPF with lean-svm, and prove the bytecode refines the Lean source for programs within the prover's reach (no calls to other programs yet).
- **`solana-lean-compiler`** ([`dennj/solana-lean`](https://github.com/dennj/solana-lean)): Apache-2.0 · custom stage1. Modified Lean 4 compiler targeting Solana SBF and WebAssembly directly from Lean.

### Rust-to-Lean Verification Pipelines
- **`aeneas`** ([`AeneasVerif/aeneas`](https://github.com/AeneasVerif/aeneas)): Apache-2.0 · 1,330 stars. Industry-standard Rust-to-Lean 4 translation framework turning safe Rust programs into pure functional Lean 4 models.
- **`charon`** ([`AeneasVerif/charon`](https://github.com/AeneasVerif/charon)): Apache-2.0 · 503 stars. Extracts Rust crates into Low-Level Borrow Calculus (LLBC) ASTs consumed by Aeneas.
- **`lusterna`** ([`Certora/lusterna`](https://github.com/Certora/lusterna)): MIT · 11 stars. Certora's Rust-to-Lean verification orchestrator wrapping Charon, Aeneas, and Lean 4 counterexample checks.
- **`solana-skills`** ([`QEDGen/solana-skills`](https://github.com/QEDGen/solana-skills)): MIT · 71 stars. Specification (`.qedspec`), property-test, Kani, and Lean 4 verification harness for Anchor, Quasar, and Pinocchio programs.

### Cryptography & Zero-Knowledge Primitives
- **`curve25519-dalek-verify`** ([`Beneficial-AI-Foundation/curve25519-dalek-lean-verify`](https://github.com/Beneficial-AI-Foundation/curve25519-dalek-lean-verify)): Apache-2.0 · `lean4:v4.31.0` · 14 stars. Formal verification of Rust's `curve25519-dalek` (Solana's Ed25519 signature curve) in Lean 4 via Aeneas.
- **`vcvio`** ([`Verified-zkEVM/VCVio`](https://github.com/Verified-zkEVM/VCVio)): Apache-2.0 · `lean4:v4.36.0` · 184 stars. Lean 4 library for machine-checked cryptographic game-hopping security proofs.
- **`proven-zk`** ([`reilabs/proven-zk`](https://github.com/reilabs/proven-zk)): Apache-2.0 · `lean4:v4.29.1` · 52 stars. Lean 4 support library for zero-knowledge circuit arithmetic and Merkle tree verification.

---

## Choosing the Right Tool

| Goal | Start With |
|---|---|
| Read live SPL / Token-2022 mint facts and flags, or a pump.fun curve | `@leansvm/mint-proof`, `GET /v1/mint/:address` |
| Prove Anchor vault, splitter, escrow, or vesting invariants | `@leansvm/vault-specs` + `@leansvm/svm-model` |
| Prove binary account encoding/decoding matches Rust Borsh | `@leansvm/borsh-lean` |
| Gate Claude Code / Codex PRs and wallet spend bounds | `@leansvm/agent-guard` |
| Check a transaction's top-level instructions before signing | `lean-solana firewall`, `POST /v1/firewall/check` |
| Check that plain-Rust vault or share logic refines a spec | `lean-solana prove` |
| Prove vault share or AMM rounding | `@leansvm/share-math`, `@leansvm/amm-math` |
| Look up a deployed program's verified build and CI-reproduced proofs | `GET /v1/programs/:programId` |
| Translate existing Rust crate code directly to Lean 4 | `charon` + `aeneas` (+ `lusterna`) |
| Verify compiled sBPF bytecode or Ed25519 / ZK crypto | `qedsvm`, `curve25519-dalek-verify`, `vcvio`, `proven-zk` |
