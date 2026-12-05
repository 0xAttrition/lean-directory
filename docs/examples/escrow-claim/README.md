# Example: proving an escrow claim with your own spec

An escrow where the recipient claims what is held. No Lean Directory spec family has this shape, so it uses `--spec-file`: you write the statement, and `prove` checks your Rust against it.

```sh
npx lean-solana@latest prove crate --spec-file claim_spec.lean --spec author.claim=escrow::claim --proofs proofs
```

From 0.5.1 `--proofs proofs` is optional: with no proof file, `prove` runs the same script itself. To start a spec like this for your own function, run `lean-solana prove scaffold crate --fn escrow::claim`.

Checked with `lean-solana` 0.5.0 on 5 Dec 2026: `proven` in 94 s, axioms `propext`, `Classical.choice` and `Quot.sound` only, kernel replay ok. With the `if e.claimed` check deleted, the run fails and the goal it prints is `e.claimed = false`.

## Files

- `crate/src/lib.rs`: `escrow::claim(e, signer) -> Result<Claimed, ClaimError>`, a plain function over plain values. A pubkey is `[u8; 32]`.
- `claim_spec.lean`: the statement, in `namespace CustomSpec`. `claim` never panics. It succeeds exactly when the escrow is unclaimed and the signer is the recipient. On success it pays out the whole held amount and leaves the escrow empty and claimed, so a second claim fails.
- `proofs/Claim.lean`: the proof. The theorem must be named `<module>_<function>_refines` (here `escrow_claim_refines`) inside `namespace UserProofs`. For a function this size, `prove_refines` finds the proof.

## Using it on your program

1. Move the claim decision and arithmetic out of the Anchor handler into a function like `claim`. It takes the escrow state and the signer's key as plain values and returns the new state and the payout. The handler loads the accounts, calls it, writes the state back and does the transfer.
2. In `claim_spec.lean`, replace `ClaimExample.Funs` with your crate's module (the package name in CamelCase, then `.Funs`) and `claim_example.escrow.claim` with your function's path, crate name first. Change the fields to yours.
3. Rename the theorem in `proofs/Claim.lean` to match your module and function.

## What a pass does and does not cover

It covers the translated `claim` function, for every input. It does not cover the Anchor handler, account loading, the token or lamport transfer, or the compiled program. Charon, Aeneas and the Lean kernel are trusted. The receipt says the function satisfies the author-supplied statement, so anyone relying on it should read `claim_spec.lean`.
