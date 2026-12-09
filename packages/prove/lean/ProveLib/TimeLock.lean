/- Spec family `timelock`: `VaultSpecs.TimeLockVault.claim`.
Rust shape: a struct with fields `beneficiary, authority: [u8; 32]`,
`total_allocation, claimed, start_slot, cliff_slot, end_slot: u64`; `claim(v, signer, current_slot, amount)` returns
a struct with fields `vault` and `paid: u64`. Any error type. -/
import ProveLib.Common
import VaultSpecs.TimeLockVault
open Aeneas Aeneas.Std Aeneas.Std.WP Result

set_option hygiene false in
/-- `claim(v, signer, slot, amount)` refines `VaultSpecs.TimeLockVault.claim` in both directions:
never panics, `Ok w` is exactly the spec result, `Err` exactly when the spec rejects. -/
macro "refines_timelock_claim" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm (enc : Array U8 32#usize → Nat) (henc : ∀ a b, enc a = enc b ↔ a = b) :
    ∀ v signer slot amount, $f v signer slot amount ⦃ r => match r with
      | .Ok w => VaultSpecs.TimeLockVault.claim
            ⟨enc v.beneficiary, enc v.authority, v.total_allocation.val, v.claimed.val, v.start_slot.val, v.cliff_slot.val, v.end_slot.val⟩
            (enc signer) slot.val amount.val =
          some ⟨⟨enc w.vault.beneficiary, enc w.vault.authority, w.vault.total_allocation.val, w.vault.claimed.val, w.vault.start_slot.val,
            w.vault.cliff_slot.val, w.vault.end_slot.val⟩, w.paid.val⟩
      | .Err _ => VaultSpecs.TimeLockVault.claim
            ⟨enc v.beneficiary, enc v.authority, v.total_allocation.val, v.claimed.val, v.start_slot.val, v.cliff_slot.val, v.end_slot.val⟩
            (enc signer) slot.val amount.val = none ⦄ := $pf)

/-- Family script: the generic script plus the bound `total * (slot - start) / (end - start) ≤ total` for `slot < end`. -/
macro "prove_timelock_claim" "[" defs:ident,* "]" "[" specs:ident,* "]" : tactic => `(tactic| (
  intro v signer slot amount
  have _hv := fun (_h : slot.val < v.end_slot.val) =>
    ProveLib.mul_div_le_left v.total_allocation.val (slot.val - v.start_slot.val) (v.end_slot.val - v.start_slot.val) (by omega)
  prove_refines [$defs,*] [$specs,*, VaultSpecs.TimeLockVault.linearVested]))
