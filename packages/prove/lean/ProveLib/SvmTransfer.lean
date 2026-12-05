/- Spec family `svm-transfer`: a lamport transfer between two shim accounts against
`SvmModel.Transfer.transferLamports` (`debitCreditTransfer` plus distinct keys and a `u64` credit bound).

Trust boundary: this proves Rust written against a small shim with plain fields (`&mut` structs), not the real
`solana_program::AccountInfo` with `Rc<RefCell<...>>` borrows. Aeneas erases `RefCell` writes, so the real type
cannot be proven this way today (docs/plan/prove-upgrades/SPIKE-B5.md). Keys are 32-byte arrays read as
little-endian base-256 `Nat`s (`keyNat`, injective), because `SvmModel` keys are `Nat`.

Rust shape: `fn(from: &mut AccountInfo, to: &mut AccountInfo, amount: u64, program_id: &[u8; 32]) -> Result<(), E>`
with `AccountInfo { key: [u8; 32], owner: [u8; 32], lamports: u64, is_signer: bool, is_writable: bool,
executable: bool }` (packages/prove/test/fixtures/svm-transfer). -/
import ProveLib.Common
import ProveLib.Arithmetic
import SvmModel.Transfer
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace ProveLib.SvmTransfer

/-- A 32-byte key as a little-endian base-256 number. -/
def keyNat (k : Array U8 32#usize) : Nat := k.val.foldr (fun b acc => b.val + 256 * acc) 0

private theorem foldr_inj : ∀ l1 l2 : List U8, l1.length = l2.length →
    l1.foldr (fun b acc => b.val + 256 * acc) 0 = l2.foldr (fun b acc => b.val + 256 * acc) 0 → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: l1, b :: l2, hl, h => by
    simp only [List.foldr_cons] at h
    have hab : a.val = b.val := by scalar_tac
    have hr : l1.foldr (fun b acc => b.val + 256 * acc) 0 = l2.foldr (fun b acc => b.val + 256 * acc) 0 := by
      scalar_tac
    rw [foldr_inj l1 l2 (by simpa using hl) hr, (UScalar.eq_equiv a b).2 hab]

/-- Distinct keys stay distinct as `Nat`s. -/
theorem keyNat_inj (x y : Array U8 32#usize) : keyNat x = keyNat y ↔ x = y :=
  ⟨fun h => Aeneas.Std.Array.ext x y (foldr_inj _ _ (x.property.trans y.property.symm) h), fun h => h ▸ rfl⟩

/-- The shim account's fields as an `SvmAccount` (the shim carries no data: length and hash are 0).
Reducible, so the `Decidable` instances the model's guards carry unfold along with the guards. -/
abbrev account (key owner : Array U8 32#usize) (lamports : U64) (isSigner isWritable executable : Bool) :
    SvmModel.Account.SvmAccount :=
  { pubkey := keyNat key, owner := keyNat owner, lamports := lamports.val, dataLen := 0, dataHash := 0,
    executable, isSigner, isWritable }

end ProveLib.SvmTransfer

set_option hygiene false in
/-- `transfer_lamports(from, to, amount, program_id)` never panics. On `Ok`: `from` loses exactly `amount`, `to`
gains exactly `amount`, the sum is unchanged, no other field changes, and `transferLamports` accepts with the same
post-states. On `Err`: `transferLamports` rejects and both accounts come back unchanged. -/
macro "refines_svm_transfer_lamports" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ a b amount pid, $f a b amount pid ⦃ r =>
      match r with
      | (.Ok (), a', b') =>
          a'.lamports.val = a.lamports.val - amount.val ∧ b'.lamports.val = b.lamports.val + amount.val ∧
          a'.lamports.val + b'.lamports.val = a.lamports.val + b.lamports.val ∧
          a' = { a with lamports := a'.lamports } ∧ b' = { b with lamports := b'.lamports } ∧
          SvmModel.Transfer.transferLamports
            (ProveLib.SvmTransfer.account a.key a.owner a.lamports a.is_signer a.is_writable a.executable)
            (ProveLib.SvmTransfer.account b.key b.owner b.lamports b.is_signer b.is_writable b.executable)
            (ProveLib.SvmTransfer.keyNat pid) amount.val =
          some (ProveLib.SvmTransfer.account a'.key a'.owner a'.lamports a'.is_signer a'.is_writable a'.executable,
            ProveLib.SvmTransfer.account b'.key b'.owner b'.lamports b'.is_signer b'.is_writable b'.executable)
      | (.Err _, a', b') =>
          SvmModel.Transfer.transferLamports
            (ProveLib.SvmTransfer.account a.key a.owner a.lamports a.is_signer a.is_writable a.executable)
            (ProveLib.SvmTransfer.account b.key b.owner b.lamports b.is_signer b.is_writable b.executable)
            (ProveLib.SvmTransfer.keyNat pid) amount.val = none ∧ a' = a ∧ b' = b ⦄ := $pf)

syntax "prove_svm_transfer" "[" ident,* "]" "[" ident,* "]" : tactic

/- Family script. The first two steps are `prove_checked`'s (ProveLib.Arithmetic): unfold the handler and the `?`
plumbing of a `Result`, then split every `if`/`match` and `step` every call, turning each checked operation into
arithmetic. `prove_checked`'s own ending does not fit: the guards come back as `b = true ↔ P` from the `[u8; 32]`
comparisons and the model's guard is a `Bool` chain over `keyNat`, so this ending unfolds the model, maps key
equality back to the arrays (`keyNat_inj`) and lets `simp_all` combine the guards. No `if` is named, so a handler
that drops a guard reaches `scalar_tac` with the spec clause it breaks. -/
open Lean in
macro_rules
  | `(tactic| prove_svm_transfer [$defs,*] [$specs,*]) => do
    let lem (d : TSyntax `ident) : TSyntax ``Lean.Parser.Tactic.simpLemma :=
      ⟨mkNode ``Lean.Parser.Tactic.simpLemma #[mkNullNode, mkNullNode, d.raw]⟩
    let ds := defs.getElems.map lem
    let ss := specs.getElems.map lem
    `(tactic| (
      intros
      simp only [$ds,*, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Aeneas.Std.U64.checked_sub,
        Aeneas.Std.U64.checked_add, lift, bind_ok]
      iterate 24 all_goals (try (first | split | step) <;> try simp only [bind_ok, spec_ok, spec_fail,
        ProveLib.Arith.checked_add_iff, ProveLib.Arith.checked_sub_iff] at *)
      all_goals (try simp only [$ss,*, SvmModel.Execution.debitCreditTransfer, SvmModel.Transfer.u64Max,
        U64.max_eq, ProveLib.SvmTransfer.account, ProveLib.SvmTransfer.keyNat_inj, ne_eq, beq_iff_eq,
        Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at *)
      all_goals (try simp_all [decide_eq_false_iff_not])
      all_goals scalar_tac))
