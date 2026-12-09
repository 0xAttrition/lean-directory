/- Spec family `escrow`: `VaultSpecs.Escrow.settle` and `cancel`.
Rust shape: a struct with fields `maker, taker: [u8; 32]`, `maker_deposit, taker_amount, taker_deposit: u64`,
`settled, cancelled: bool`; `settle(e, signer, payment)` returns `escrow, to_maker, to_taker`; cancel returns
`escrow, refund_to_maker, refund_to_taker`. Any error type. -/
import ProveLib.Common
import VaultSpecs.Escrow
open Aeneas Aeneas.Std Aeneas.Std.WP Result

set_option hygiene false in
/-- `settle(e, signer, payment)` refines `VaultSpecs.Escrow.settle` in both directions: never panics,
`Ok w` is exactly the spec result, `Err` exactly when the spec rejects. -/
macro "refines_escrow_settle" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm (enc : Array U8 32#usize → Nat) (henc : ∀ a b, enc a = enc b ↔ a = b) :
    ∀ e signer payment, $f e signer payment ⦃ r => match r with
      | .Ok w => VaultSpecs.Escrow.settle
            ⟨enc e.maker, enc e.taker, e.maker_deposit.val, e.taker_amount.val, e.taker_deposit.val, e.settled, e.cancelled⟩ (enc signer) payment.val =
          some ⟨⟨enc w.escrow.maker, enc w.escrow.taker, w.escrow.maker_deposit.val, w.escrow.taker_amount.val, w.escrow.taker_deposit.val,
            w.escrow.settled, w.escrow.cancelled⟩, w.to_maker.val, w.to_taker.val⟩
      | .Err _ => VaultSpecs.Escrow.settle
            ⟨enc e.maker, enc e.taker, e.maker_deposit.val, e.taker_amount.val, e.taker_deposit.val, e.settled, e.cancelled⟩ (enc signer) payment.val =
          none ⦄ := $pf)

set_option hygiene false in
/-- `cancel(e, signer)` refines `VaultSpecs.Escrow.cancel` in both directions. -/
macro "refines_escrow_cancel" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm (enc : Array U8 32#usize → Nat) (henc : ∀ a b, enc a = enc b ↔ a = b) :
    ∀ e signer, $f e signer ⦃ r => match r with
      | .Ok w => VaultSpecs.Escrow.cancel
            ⟨enc e.maker, enc e.taker, e.maker_deposit.val, e.taker_amount.val, e.taker_deposit.val, e.settled, e.cancelled⟩ (enc signer) =
          some ⟨⟨enc w.escrow.maker, enc w.escrow.taker, w.escrow.maker_deposit.val, w.escrow.taker_amount.val, w.escrow.taker_deposit.val,
            w.escrow.settled, w.escrow.cancelled⟩, w.refund_to_maker.val, w.refund_to_taker.val⟩
      | .Err _ => VaultSpecs.Escrow.cancel
            ⟨enc e.maker, enc e.taker, e.maker_deposit.val, e.taker_amount.val, e.taker_deposit.val, e.settled, e.cancelled⟩ (enc signer) =
          none ⦄ := $pf)
