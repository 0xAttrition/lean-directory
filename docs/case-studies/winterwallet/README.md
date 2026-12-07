# Winterwallet: does the signature check always finish?

[Winterwallet](https://github.com/blueshift-gg/winterwallet) verifies Winternitz one-time signatures on Solana. This study takes the two verify functions from its `core` crate and proves one property in Lean: for every signature size the crate allows, `verify` and `verify_prehashed` return on every input, with no panic, no out-of-bounds access and no endless loop.

It does not prove that verify accepts only valid signatures. That would need a statement about the result, and SHA-256 inside the proof.

## What the proof rests on

The receipt lists every item below under `assumptions`, and each proven line ends "given 2 stated contracts and 2 tested models".

- **Stated contracts.** `sha256_model::hash` and `hashv` are sealed: they are not translated, and the proof assumes they return on every input. They stand in for `solana_sha256_hasher`, which `prove` cannot build (its off-chain dependencies have build scripts).
- **Tested models.** `merklize` and `recover_pubkey_prehashed` use `MaybeUninit` and raw pointer reads, which Aeneas refuses. The proof goes through `merklize_safe` and `recover_pubkey_prehashed_safe`, written beside them. The crate test `merklize_safe_and_recover_pubkey_prehashed_safe_match_the_originals` ran on the unchanged source in its own container before the proof and passed: 200 seeded inputs for each allowed `N`.
- **Sealed and unused.** The byte views, the `TryFrom` casts, `Display`, `Debug` and the public `hash` wrapper are left untranslated. The verify path does not call them.
- **Hand proofs.** The loops over a generic `N` are proven in `proofs/Verify.lean` with `loop.spec_decr_nat`: each loop gets a measure that falls and an invariant.

## Files

- `crate/`: the extracted crate. `EXTRACTION.md` lists every change from upstream as a diff, with upstream blob ids.
- `spec.lean`: the statement proven.
- `proofs/Verify.lean`: the loop proofs.
- The receipt: `studies/winterwallet/receipts/`.

## Reproduce

Needs the Docker runner (`lean-solana prove setup --runner docker`). From the repository root:

```sh
node packages/prove/bin/prove.mjs docs/case-studies/winterwallet/crate --runner docker --json \
  --spec-file docs/case-studies/winterwallet/spec.lean --proofs docs/case-studies/winterwallet/proofs \
  --spec author.verify_prehashed=signature::WinternitzSignature::verify_prehashed,author.verify=signature::WinternitzSignature::verify \
  --seal 'crate::sha256_model::hash' --seal 'crate::sha256_model::hashv' \
  --seal 'crate::pubkey::_::as_bytes' --seal 'crate::signature::_::as_bytes' --seal 'crate::signature::_::hash' \
  --seal 'crate::pubkey::{impl core::convert::TryFrom<_> for _}::try_from' \
  --seal 'crate::signature::{impl core::convert::TryFrom<_> for _}::try_from' \
  --seal 'crate::pubkey::{impl core::fmt::Display for _}::fmt' --seal 'crate::pubkey::{impl core::fmt::Debug for _}::fmt' \
  --seal 'crate::signature::{impl core::fmt::Display for _}::fmt' --seal 'crate::signature::{impl core::fmt::Debug for _}::fmt' \
  --seal 'crate::error::{impl core::fmt::Display for _}::fmt' \
  --assume-returns sha256_model::hash,sha256_model::hashv \
  --model pubkey::WinternitzPubkey::merklize=merklize_safe \
  --model signature::WinternitzSignature::recover_pubkey_prehashed=recover_pubkey_prehashed_safe
```

This study is independent work. The winterwallet authors did not request or review it.
