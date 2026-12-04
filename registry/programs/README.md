# Program attestations

One file per program: `<programId>.json`, inputs only, validated against `../program.schema.json`.

`records/<programId>.json` holds a reproduction record sealed by `.github/workflows/verify-programs.yml`. That workflow runs on `pull_request_target`, so its scripts (`../program-ci.mjs`), the image allowlist (`../solana-verify-images.mjs`) and the CLI come from the base branch, and the PR's files are read as bounded JSON data. In one job it fetches the attested commit into two fresh copies with git, builds the first with solana-verify 0.6.0's build sequence in an allowlisted image (source mounted read-only, network off after `cargo fetch`, cargo only in that container), reads the logic crate's resolved features from cargo in that container, checks the second copy is still exactly the commit, runs `lean-solana prove` on it with exactly those features, reads the live deployment, and seals the record. Maintainers copy records from that run's artifact. Every PR that adds or changes a record reruns the job, and the check fails if the committed record's input, build, deployment or prove sections differ from the fresh run (run metadata is not compared).

A verifiable build trusts the attested source's own build process: build scripts and proc macros run inside the build container. Source-to-proof equivalence is checked (same commit, read-only source, same resolved features, no logic-crate build script, no `.cargo/config`), not proven. See `../CONTRIBUTING-PROGRAM.md` for the full list of limits.

What this enforces depends on two settings Kay controls: the `reproduce` check must be required on `main`, and changes to `records/` must need review. Without them a maintainer could merge a record CI did not produce.

This folder is empty on purpose: no program has passed CI reproduction yet. See `../CONTRIBUTING-PROGRAM.md` to submit one.
