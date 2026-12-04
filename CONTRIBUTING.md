# Contributing to Lean Directory

Lean Directory was formerly called LeanSVM, and the packages keep their `@leansvm/*` names.

To add a tool to the registry, follow [`registry/CONTRIBUTING-TOOL.md`](./registry/CONTRIBUTING-TOOL.md). To submit a program attestation, follow [`registry/CONTRIBUTING-PROGRAM.md`](./registry/CONTRIBUTING-PROGRAM.md). This page covers changes to the libraries, the API, the MCP server and the CLI.

Contributions follow these rules:

1. **Zero `sorry` and zero custom `axiom`.** Every production `.lean` file under `packages/` must compile with `lake build`. `npm test` scans those files (excluding `mutations/`) for `sorry` and `axiom` declarations before it builds. `npm run build:registry` fails if any public theorem's `#print axioms` names anything other than `propext`, `Quot.sound` and `Classical.choice`, so `native_decide` is not accepted.
2. **No new dependencies.** Lean libraries depend on Lean 4 core only (no Mathlib). The JS packages and the Worker have no npm dependencies, so the same code runs in Node and in Cloudflare Workers.
3. **Every bug fix carries a failing test or mutation.** A mutation file is the production module with one line changed. Its test compiles the unmodified control first, then requires the kernel to reject the mutation inside the theorem it names. For `vault-specs`, run `node packages/vault-specs/bin/verify-mutations.mjs --write` after changing a production module to regenerate the mutation files.
4. **Traceability.** Every `// @lean-theorem <FQN>` tag in the Anchor references, every `INVARIANTS` and `*_THEOREMS` entry, and every byte-offset table in a README must match the Lean source on disk.
5. **Computed counts only.** Theorem, file, tool, template and program counts in docs, the site and the CLI come from `registry/` or a test run, never typed by hand.

## Local verification

Requires Node 20.11+ (CI uses Node 24) and Lean 4 through elan. Each library pins `leanprover/lean4:v4.36.0` in its `lean-toolchain`.

```bash
npm test
```

`npm test` runs `scripts/run-all.mjs`: the `sorry`/`axiom` scan, `lake build` in the seven Lean libraries, the vault mutation check, then `node --test` with explicit file paths in each library, `packages/prove`, `packages/mcp`, `packages/cli`, `scripts` and `apps/workbench`. The CLI suite scaffolds every template and builds it with `lake build` against this checkout, and packs the npm package and runs it from outside the repo.

If you change Lean files, manifests, templates or `registry/programs/`, run `npm run build:registry` and commit the regenerated `registry/index.*` and `registry/programs.index.*`. CI runs `npm run check:registry` and fails when they are stale.

Live network tests stay off by default: set `MINT_PROOF_LIVE=1` for the mainnet mint test and `LEANSVM_PROVE_LIVE=1` for the `prove` pipeline (needs `lean-solana prove setup`).

On Windows, run from an uppercase `C:\` working directory.
