# Lean Directory

The permissionless API for Lean on Solana. Lean Directory lists Lean 4 formal-verification tools for Solana and serves them as JSON at [lean.directory](https://lean.directory). Five core libraries live in this repository and are built and kernel-checked on every commit. Other Lean projects for Solana are indexed from GitHub.

No API key, no sign-up. Anyone can add a tool with a pull request: see [Add a tool](#add-a-tool).

Lean Directory is independent and not affiliated with the Lean FRO or the Solana Foundation.

## Quick start

```bash
# Find a library
curl "https://lean.directory/v1/tools?q=vault"

# Read its kernel check: build result, theorem count, axioms, sorry count, source hashes
curl https://lean.directory/v1/tools/vault-specs/verify

# Scaffold a Lean 4 project pinned to the checked libraries, then build it
npx lean-solana init full
cd leansvm-full && lake build
```

`lake build` needs Lean 4 through [elan](https://github.com/leanprover/elan). The project pins its own toolchain.

## API (`/v1/*`, CORS-open)

Base URL `https://lean.directory`. Defined in `apps/workbench/src/worker.mjs`.

| Endpoint | Returns |
|---|---|
| `GET /v1` | Registry discovery: `apiVersion`, `toolchain`, `registrySha256`, `stats` (tool, Lean file and theorem counts), `endpoints`, `templates` |
| `GET /v1/tools` | All tools. Filter with `?tier=core\|ecosystem\|community`, `?category=`, `?q=` (matches slug, package name, summary) |
| `GET /v1/tools/:slug` | One tool: manifest, `install.lakeRequire` snippet, per-file SHA-256s and theorem names under `verification.files` |
| `GET /v1/tools/:slug/verify` | The tool's `verification` block: axiom list, sorry and custom-axiom counts, `sourceSha256`, `reproduceCmd` |
| `GET /v1/init?template=<name>&name=<project>` | Starter repo as a `files` array. Templates: `svm-model`, `borsh-lean`, `mint-proof`, `vault-specs`, `agent-guard`, `full` (default). Unknown template returns 400 |
| `GET /v1/diff/:slug?from=&to=` | Release changes between two versions, a `breaking` flag and migration notes |
| `GET /v1/schema` | Submission schema plus the acceptance rules (`sorryCount`, `allowedAxioms`, licenses) |
| `POST /api/vault-check` | Body `{ "mutations": ["skip_signer_check"] }`. Evaluates vault exploit toggles and returns `verified`, `activeBugs`, `failedTheorems`, `leanSource`, `kernelOutput` |

The workbench also serves `GET /api/health`, `GET /api/packages`, `GET /api/inspect?mint=`, `POST /api/guard-check`, `POST /api/guard-scan` and `POST /api/tx-policy`. See [`docs/CONTRACTS.md`](./docs/CONTRACTS.md).

Counts (tools, theorems, Lean files) are computed by `scripts/build-registry.mjs`. Read them from `GET /v1` (`stats`) or `registry/index.json`.

## CLI

Published on npm as [`lean-solana`](https://www.npmjs.com/package/lean-solana). It carries a copy of the registry, so it works offline.

```bash
npx lean-solana init svm-model --dir ./my-svm-proof   # scaffold a starter (template defaults to full)
npx lean-solana list                                  # every tool (flags: --tier, --category, --json)
npx lean-solana verify borsh-lean                     # a tool's kernel check
npx lean-solana diff vault-specs --from 0.1.0 --to 0.2.0
```

`init` also takes `--name`, `--force`, `--json` and `--api https://lean.directory` (fetch the starter from the live API instead of the bundled registry). Templates: `svm-model`, `borsh-lean`, `mint-proof`, `vault-specs`, `agent-guard`, `full`.

From a checkout, run the same commands with `node packages/cli/bin/leansvm.mjs`. `node packages/cli/pack.mjs` builds the npm package into `packages/cli/npm/`.

## Core packages (`tier: "core"`)

Each package has a `lean-toolchain` pinned to `leanprover/lean4:v4.36.0`, no Mathlib dependency, and passes the repo's `sorry` and custom `axiom` scan. `npm run build:registry` runs `lake build` and `#print axioms` on every public theorem and records the result in `registry/index.json`. The axioms recorded are `Classical.choice`, `Quot.sound` and `propext`.

| Package | Lean files | Theorems | Tests | Purpose |
|---|---|---|---|---|
| [`@leansvm/svm-model`](./packages/svm-model/README.md) | 3 | 19 | 17 | Account model, rent formula (`0B = 890,880`, `82B = 1,461,600`), owner/signer/writable/executable guards, CPI privilege non-escalation, multi-instruction lamport conservation |
| [`@leansvm/borsh-lean`](./packages/borsh-lean/README.md) | 3 | 25 | 16 | Borsh little-endian `u8/u16/u32/u64/Bool` roundtrips, 36-byte SPL `COption<Pubkey>`, Anchor 8-byte discriminators, bounded `BorshVec` |
| [`@leansvm/mint-proof`](./packages/mint-proof/README.md) | 5 | 29 | 25 | SPL Mint (82 bytes), Token-2022 TLV dangerous extensions, pump.fun bonding curve and `FeeSharingConfig` decoders, RPC CLI with `--verify` |
| [`@leansvm/vault-specs`](./packages/vault-specs/README.md) | 6 | 28 | 20 | TokenVault, FeeSplitter, Escrow, TimeLockVault, multi-step traces, Anchor `// @lean-theorem` audit, 6 exploit mutations that `lean` rejects |
| [`@leansvm/agent-guard`](./packages/agent-guard/README.md) | 6 | 35 | 31 | MoneyMath, Slippage, Lease, Transaction and Reconciliation proofs, static JS/TS money-bug scanner, 6-tool stdio MCP server |
| [`lean-solana`](./packages/cli/package.json) | none | none | 4 | The CLI, published to npm as `lean-solana` |
| [`apps/workbench`](./apps/workbench) | none | none | 11 | Cloudflare Worker (API and UI), deployed to `lean.directory` by `wrangler.jsonc` |

Lean file and theorem totals for the five Lean packages: 23 files, 136 theorems. Test counts come from `node --test` in each package.

## Ecosystem index (`tier: "ecosystem"`)

External GitHub projects listed in `registry/ecosystem.json` with `verification.status: "indexed-external"`. They are not built or audited here. Details in [`docs/ECOSYSTEM-TOOLS.md`](./docs/ECOSYSTEM-TOOLS.md), live list at `/v1/tools?tier=ecosystem`.

- Solana runtime and clients: `solana-foundation/leanprover-solanalib`, `QEDGen/qedsvm`, `MidTermDev/lean-Solana-client`, `dennj/solana-lean`
- Rust-to-Lean pipelines: `AeneasVerif/aeneas`, `AeneasVerif/charon`, `Certora/lusterna`, `QEDGen/solana-skills`
- Cryptography and ZK: `Beneficial-AI-Foundation/curve25519-dalek-lean-verify`, `Verified-zkEVM/VCVio`, `reilabs/proven-zk`

## Add a tool

Lean Directory is permissionless: tools are added by pull request, and CI checks every one.

- **Ecosystem listing:** your Lean project stays in your own repository. Add one entry to `registry/ecosystem.json`. About 10 minutes.
- **Core library:** the library lives in `packages/<slug>` and every public theorem is kernel-checked on every build.

The full guide, with a template entry, the acceptance rules and the review steps, is in [`registry/CONTRIBUTING-TOOL.md`](./registry/CONTRIBUTING-TOOL.md). To suggest a tool without writing the entry, [open an issue](https://github.com/kaylum54/lean-directory/issues/new?template=suggest-a-tool.yml).

## Run locally

Requires Node 20.11+ (CI uses Node 24) and Lean 4 through [elan](https://github.com/leanprover/elan); each package pins its toolchain.

```bash
npm test                                      # sorry/axiom scan, lake build x5, mutation check, node --test x7
node --test apps/workbench/test/workbench.test.mjs
node apps/workbench/scripts/dev-server.mjs    # http://127.0.0.1:4321 (PORT env overrides)
npm run build:registry                        # rebuilds registry/index.json and index.mjs; runs lake build
```

## Documentation

- [Tool catalog](./docs/ECOSYSTEM-TOOLS.md)
- [Submitting a tool](./registry/CONTRIBUTING-TOOL.md) and [JSON Schema](./registry/tool.schema.json)
- [Architecture](./docs/ARCHITECTURE.md), [Contracts](./docs/CONTRACTS.md), [Security policy](./SECURITY.md), [Contributing](./CONTRIBUTING.md)

## License

MIT, see [`LICENSE`](./LICENSE).
