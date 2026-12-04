# Add a tool to Lean Directory

Lean Directory lists Lean 4 tools for Solana and serves them at [lean.directory](https://lean.directory) through `GET /v1/tools`. Anyone can add a tool by opening a pull request against this repository. CI runs the full check on every pull request, and a merged tool appears on the live API at the next deploy.

There are two ways in. Pick the one that matches where your code lives.

| | Ecosystem listing | Core library |
|---|---|---|
| Where the code lives | Your own GitHub repository | Inside this repository, under `packages/<slug>` |
| What you change | One entry in `registry/ecosystem.json` | A package folder plus `registry/manifests/<slug>.json` |
| What we check | The repository exists, is public, is Lean 4 and has an accepted licence | `lake build`, no `sorry`, no custom axioms, `#print axioms` on every public theorem |
| What the API shows | `tier: "ecosystem"`, `verification.status: "indexed-external"` | `tier: "core"`, a full kernel check at `/v1/tools/<slug>/verify` |
| Typical effort | 10 minutes | A day or more |

If you're unsure, start with an ecosystem listing. A listed tool can move to core later.

## Before you start

- A GitHub account and a fork of [`kaylum54/lean-directory`](https://github.com/kaylum54/lean-directory).
- Node 20.11 or newer (CI uses Node 24).
- For a core library: Lean 4 through [elan](https://github.com/leanprover/elan). This repo pins `leanprover/lean4:v4.36.0`.

```bash
git clone https://github.com/<you>/lean-directory
cd lean-directory
npm test          # should pass before you change anything
```

## Path 1: an ecosystem listing

Use this for a Lean 4 project about Solana that lives in its own repository: a model of the SVM, a Rust-to-Lean pipeline, a verified library, a client.

**What gets accepted**
- The repository is public on GitHub and its main language is Lean.
- It has a `lean-toolchain` file.
- Its licence is MIT, Apache-2.0 or BSD-3-Clause.
- It relates to Solana: programs, the runtime, serialization, tokens, cryptography Solana uses, or tooling for any of those.
- The summary describes what the code does today. Claims the repository doesn't back up are edited out in review.

**Steps**

1. Create a branch: `git checkout -b add-<slug>`.
2. Open `registry/ecosystem.json` and add one object to the end of the array. Copy this and fill it in:

```json
{
  "slug": "your-tool",
  "packageName": "owner/repo",
  "version": "main",
  "tier": "ecosystem",
  "category": "svm-model",
  "summary": "One sentence on what the code does, under 160 characters.",
  "license": "MIT",
  "repository": {
    "url": "https://github.com/owner/repo",
    "owner": "owner",
    "repo": "repo",
    "defaultBranch": "main"
  },
  "github": {
    "stars": 0,
    "language": "Lean",
    "pushedAt": "2026-12-01T00:00:00Z",
    "indexedAt": "2026-12-03T00:00:00Z"
  },
  "lean": {
    "toolchain": "leanprover/lean4:v4.36.0",
    "rootModule": "YourRootModule",
    "requiresMathlib": false
  },
  "solana": {
    "programs": ["System", "SPL-Token"],
    "useCase": "One sentence on how a Solana builder would use it."
  },
  "install": {
    "cli": "git clone https://github.com/owner/repo.git && cd repo && lake build",
    "lakeRequire": "[[require]]\nname = \"YourPackage\"\ngit = \"https://github.com/owner/repo\"\nrev = \"main\""
  },
  "verification": {
    "status": "indexed-external",
    "note": "Metadata and lean-toolchain read from the GitHub repository."
  }
}
```

Field notes:
- `slug`: lowercase letters, numbers and hyphens. It must not match an existing slug (`GET https://lean.directory/v1/tools` lists them).
- `category`: one of `svm-model`, `serialization`, `token`, `vault`, `defi`, `agent`, `cryptography`, `rust-bridge`.
- `github.stars` and `github.pushedAt`: copy from the repository page. `indexedAt` is today's date. Reviewers refresh both before merging.
- `lean.toolchain`: the exact contents of the repository's `lean-toolchain` file.
- `install.lakeRequire`: the block a user pastes into their own `lakefile.toml`. `name` must match the package name in your lakefile.

3. Rebuild the registry and run the tests:

```bash
npm run build:registry
npm test
```

`build:registry` rewrites `registry/index.json` and `registry/index.mjs`. Commit both along with `ecosystem.json`.

4. Push the branch and open a pull request. The template asks for the checklist below.

## Path 2: a core library

Use this for a Lean 4 library written to live inside Lean Directory, where every public theorem is checked by the kernel on every build. Core libraries are what `/v1/tools/<slug>/verify` reports on, and what `lean-solana init` scaffolds from.

**What gets accepted** (enforced by `scripts/build-registry.mjs` and CI)
1. No `sorry` anywhere in the package's `.lean` files. Comments are stripped before the scan.
2. No `axiom` declarations of your own.
3. `#print axioms` on every public theorem shows only `propext`, `Quot.sound` and `Classical.choice`. `native_decide` (which adds `Lean.ofReduceBool` and `Lean.trustCompiler`) is refused.
4. `lake build` exits 0 in the package directory.
5. Licence MIT, Apache-2.0 or BSD-3-Clause.
6. Lean 4 core only, with no Mathlib, and the toolchain this repo pins.
7. Tests: a `test/` folder with `node --test` files that check the Lean source matches what the README claims (theorem names, byte layouts, constants).

**Steps**

1. Create a branch: `git checkout -b core-<slug>`.
2. Add the package at `packages/<slug>/`:

```
packages/<slug>/
  lean-toolchain         # leanprover/lean4:v4.36.0
  lakefile.toml
  <RootModule>.lean      # imports the modules below
  <RootModule>/*.lean    # the theorems
  test/*.test.mjs        # node --test
  README.md              # what it proves, theorem table, how to use it
```

`packages/svm-model` is the smallest complete example to copy.

3. Add `registry/manifests/<slug>.json`. Copy `registry/manifests/svm-model.json` and change every field. It must match [`tool.schema.json`](./tool.schema.json). Set `tier` to `core` and `repository.path` to `packages/<slug>`.
4. Register the package in `scripts/run-all.mjs` so `npm test` builds and tests it, following the existing entries.
5. Build and check:

```bash
cd packages/<slug> && lake build && cd ../..
npm run build:registry      # runs lake build and #print axioms, writes registry/index.*
npm test
```

`build:registry` stops with an error if it finds a `sorry`, a custom axiom or a failed build. The line it prints for your package (`VERIFIED [core] <slug>@<version> | N theorems | 0 sorry | axioms=[...]`) goes in your pull request description.

6. Commit the package, the manifest and the regenerated `registry/index.json` and `registry/index.mjs`. Push and open a pull request.

Core libraries don't get their own `lean-solana init` template automatically. The template list lives in `registry/templates.mjs`; propose one in the same pull request if your library suits a starter project.

## Pull request checklist

The pull request template repeats this list.

- [ ] One tool per pull request.
- [ ] `npm test` passes locally.
- [ ] `registry/index.json` and `registry/index.mjs` are regenerated with `npm run build:registry` and committed.
- [ ] The licence is MIT, Apache-2.0 or BSD-3-Clause.
- [ ] The summary says what the code does today.
- [ ] Core only: the `VERIFIED [core]` line from `build:registry` is pasted in the description.

## What happens next

1. CI (`.github/workflows/verify.yml`) installs Lean, builds every core package and runs every test. A red check means the pull request can't merge yet; the log shows which step failed.
2. A maintainer reviews the entry: the repository is real and public, the licence matches, the summary is accurate and the category fits. Expect edits to the summary.
3. After merge, the tool appears at `https://lean.directory/v1/tools/<slug>` from the next deploy.

## Changing or removing a listing

Open a pull request that edits or deletes the entry, with a line on why. Authors can ask for their own tool to be removed at any time and it will be.

## Ground rules

- Don't use "official" in a summary, and don't describe a tool as endorsed by the Lean FRO, the Solana Foundation or anyone else unless they say so publicly.
- Don't submit someone else's repository with a summary they would disagree with. If you're not the author, say so in the pull request.
- Security issues in a listed tool go to that tool's maintainers. Issues in Lean Directory itself go through [SECURITY.md](../SECURITY.md).
