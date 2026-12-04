/- Spec family `token-vault`: `VaultSpecs.TokenVault.withdraw` and `deposit`.
Rust shape: a struct with fields `authority: [u8; 32]`, `balance: u64`, `locked: bool`;
withdraw returns a struct with fields `vault` and `paid: u64`. Any error type. -/
import ProveLib.Common
import VaultSpecs.TokenVault
open Aeneas Aeneas.Std Aeneas.Std.WP Result

set_option hygiene false in
/-- `withdraw(v, signer, amount)` refines `VaultSpecs.TokenVault.withdraw` in both directions:
it never panics, `Ok w` means the spec returns exactly `w`, and `Err` means the spec rejects.
`enc` is any injective encoding of 32-byte keys into the spec's `Nat` keys. -/
macro "refines_token_vault_withdraw" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm (enc : Array U8 32#usize → Nat) (henc : ∀ a b, enc a = enc b ↔ a = b) :
    ∀ v signer amount, $f v signer amount ⦃ r => match r with
      | .Ok w => VaultSpecs.TokenVault.withdraw ⟨enc v.authority, v.balance.val, v.locked⟩ (enc signer) amount.val =
          some ⟨⟨enc w.vault.authority, w.vault.balance.val, w.vault.locked⟩, w.paid.val⟩
      | .Err _ => VaultSpecs.TokenVault.withdraw ⟨enc v.authority, v.balance.val, v.locked⟩ (enc signer) amount.val =
          none ⦄ := $pf)

set_option hygiene false in
/-- `deposit(v, amount)` refines `VaultSpecs.TokenVault.deposit`: it never panics, `Ok w` equals the spec
state, and `Err` happens only when the spec's new balance does not fit in `u64`. -/
macro "refines_token_vault_deposit" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm (enc : Array U8 32#usize → Nat) (henc : ∀ a b, enc a = enc b ↔ a = b) :
    ∀ v amount, $f v amount ⦃ r => match r with
      | .Ok w => (⟨enc w.authority, w.balance.val, w.locked⟩ : VaultSpecs.TokenVault.VaultState) =
          VaultSpecs.TokenVault.deposit ⟨enc v.authority, v.balance.val, v.locked⟩ amount.val
      | .Err _ => U64.max < (VaultSpecs.TokenVault.deposit ⟨enc v.authority, v.balance.val, v.locked⟩ amount.val).balance ⦄ :=
  $pf)
