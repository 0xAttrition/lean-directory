# Contributing to Lean Directory

Lean Directory was formerly called LeanSVM, and the Lean packages keep their `@leansvm/*` names.

To add a tool to the registry, follow [`registry/CONTRIBUTING-TOOL.md`](./registry/CONTRIBUTING-TOOL.md). This page covers changes to the libraries, the API and the CLI.

Contributions follow four rules:

1. **Zero `sorry` and zero custom `axiom`.** Every production `.lean` file under `packages/` must compile with `lake build`. `npm test` scans those files (excluding `mutations/`) for `sorry` and `axiom` declarations before it builds.
2. **No new dependencies.** Lean packages depend on Lean 4 core only (no Mathlib). The JS packages and the workbench have no npm dependencies, so the same code runs in Node and in Cloudflare Workers.
3. **Every bug fix carries a failing test or mutation.** For `vault-specs`, add a mutation under `packages/vault-specs/mutations/` that `lean` rejects. `node bin/verify-mutations.mjs` checks it.
4. **Traceability.** Every `// @lean-theorem <FQN>` tag in `packages/vault-specs/anchor/*.rs`, every `INVARIANTS` and `*_THEOREMS` entry, and every byte-offset table in a README must match the Lean source on disk.

## Local verification

Requires Node 20.11+ (CI uses Node 24) and Lean 4 through elan. Each package pins `leanprover/lean4:v4.36.0` in its `lean-toolchain`.

```bash
npm test
```

`npm test` runs `scripts/run-all.mjs`: the `sorry`/`axiom` scan, `lake build` in the five Lean packages, the vault mutation check, then `node --test` in the five Lean packages, `packages/cli` and `apps/workbench`. If you change Lean files or manifests, also run `npm run build:registry` and commit the regenerated `registry/index.json` and `registry/index.mjs`.

On Windows, run from an uppercase `C:\` working directory.

To add a tool to the registry, see [`registry/CONTRIBUTING-TOOL.md`](./registry/CONTRIBUTING-TOOL.md).
