# Security Policy

## Scope of formal proofs

Lean Directory (formerly LeanSVM) packages model Solana behavior and binary layouts in Lean 4 and check them with the Lean kernel (`leanprover/lean4:v4.36.0`). The core packages contain no `sorry` and no custom axioms; the audited axioms are `Classical.choice`, `Quot.sound` and `propext` (see `verification.axioms` at `/v1/tools/<slug>/verify`).

What is proven:

1. Every public theorem in the five Lean libraries (`packages/svm-model/SvmModel`, `packages/borsh-lean/BorshLean`, `packages/mint-proof/MintProof`, `packages/vault-specs/VaultSpecs`, `packages/agent-guard/AgentGuard`) holds for all inputs of the Lean model. Examples: lamport conservation, bps bounds, reserve floors, SPL/Token-2022/curve/fee-sharing layout predicates, and single- and multi-step vault invariants.

What is not proven:

- That the Lean models match the deployed programs. The Rust/Anchor references in `packages/vault-specs/anchor/` are linked to theorems by `// @lean-theorem` tags and checked for matching names, not by a verified compiler. Have them audited independently before they hold mainnet funds.
- `cargo build-sbf` output, Solana runtime behavior outside the modeled accounts (see each package README for its scope), RPC honesty, and later protocol or program upgrades.
- Fixed-width integer overflow: the models use unbounded `Nat`.
- Ecosystem tools (`tier: "ecosystem"`). They are third-party repositories that are indexed, not audited here.

## Reporting a vulnerability

Report a soundness issue in a Lean specification, a mismatch between a Lean model and an on-chain layout, or a security issue in the CLI, the agent-guard MCP server or the workbench Worker.

- Do not open a public issue with a working exploit against a live deployment.
- Report privately with a minimal reproduction (a `.lean` counterexample or a failing test). Use [GitHub private vulnerability reporting](https://github.com/kaylum54/lean-directory/security/advisories/new).
- Verified fixes land with a regression test and, where it applies, a mutation file that the Lean kernel rejects.

The workbench and CLI never hold private keys, sign transactions or take custody of funds.
