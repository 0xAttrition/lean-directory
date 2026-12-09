# qday-verdicts

Lean 4 proofs for the verdict rule of [qday](https://github.com/frozzhub/qday) (MIT), a Rust CLI that simulates Q-Day (ed25519 broken) on Solana accounts and reports EXPOSED, INDIRECT, SAFE or UNKNOWN. From the facts qday gathers about an account (its kind, and for each control route who can sign), the rule decides to attack, or reports INDIRECT, SAFE or UNKNOWN. These files prove that decision never says SAFE or INDIRECT when an on-curve route can take funds.

Core Lean 4 only, no Mathlib, no `native_decide`. Toolchain `leanprover/lean4:v4.36.0`. The registry build runs `#print axioms` on every theorem.

## Theorems

All are universally quantified. They live in `QdayVerdicts/Theorems.lean`; the rule is in `QdayVerdicts/Rules.lean`.

| Theorem | Statement |
|---|---|
| `no_safe_or_indirect_when_attackable` | If any control route of an account is an on-curve key, or a multisig whose on-curve slots are at least m (m >= 1), the verdict is never SAFE and never INDIRECT. |
| `multisig_attackable_iff` | A multisig is attackable if and only if 1 <= m and m <= the number of on-curve slots. Slots are counted, not distinct keys. |
| `multisig_below_threshold` | Fewer on-curve slots than m means not attackable, whatever the member count. |
| `multisig_zero` | m = 0 is never attackable. SPL rejects m = 0 multisigs as invalid, so this case cannot exist on chain. |
| `multisig_dead_slots` | A multisig with only off-curve or unsignable slots is never attackable. |
| `dead_never_attackable` | Off-curve, unsignable (small-order) and absent routes are never attackable. |
| `attack_implies_attackable_route` | The rule only plans an attack through a route that is attackable, so off-curve and unsignable addresses never give an attack. |
| `safe_iff` | The verdict is SAFE exactly for a mint with no mint authority, no freeze authority, no permanent delegate and no other extension, or a program with its upgrade authority removed. |
| `unclassified_is_unknown` | No account, an unrecognised account, or an unreadable token-program account gives UNKNOWN. |

Helper lemmas: `firstAttackable_some`, `firstAttackable_none`.

Two modelling choices. A frozen or empty token account is judged by its owner only, so its route list is just the owner. A Token-2022 permanent delegate or any other mint extension makes a mint UNKNOWN unless a mint or freeze authority is attackable.

## What is not proved

- That qday's local test chain (a LiteSVM copy of the account state) behaves like mainnet validators.
- That the RPC data is true or complete.
- Parsing: that account bytes are read into the right facts (is this address on-curve, which slots a multisig has, which routes a token account has). The proof starts from the facts.
- That the attack runs: `attack` means "an ed25519 route exists". EXPOSED still needs the theft to be read back in the fork, and a failed attack is reported UNKNOWN.
- That the Lean model is the Rust code. qday checks that with a diff test over 20,000 generated fact sets (`tests/lean_diff.rs` in the qday repo). It is a test, not a proof.

## Use

```toml
[[require]]
name = "qday-verdicts"
git = "https://github.com/kaylum54/lean-directory"
subDir = "packages/qday-verdicts"
rev = "v0.5.2"
```

Then `import QdayVerdicts`. Source of the Rust tool: https://github.com/frozzhub/qday
