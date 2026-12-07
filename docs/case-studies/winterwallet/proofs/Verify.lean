/- Loop proofs for the winterwallet verify path: each loop gets a measure and an invariant (loop.spec_decr_nat). -/
import CustomSpec
import ProveLib.Common
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow

namespace winterwallet_core

@[step]
theorem chain_spec (seed : Array Std.U8 32#usize) (iters : Std.U8) : chain seed iters ⦃ _ => True ⦄ := by
  unfold chain chain_loop
  apply loop.spec_decr_nat (fun (p : core.ops.range.Range Std.U8 × Array Std.U8 32#usize) => p.1.end.val - p.1.start.val)
    (fun p => p.1.end = iters)
  · rintro ⟨it, cur⟩ hinv
    unfold chain_loop.body sha256_model.hash sha256_model.Hash.to_bytes
    step*
    split at o_post <;> simp_all <;> scalar_tac
  · rfl

theorem assert_n_bounds {N : Std.Usize} (h : assert_n N = ok ()) : 16 ≤ N.val ∧ N.val ≤ 32 := by
  unfold assert_n at h
  by_cases h1 : N >= 16#usize <;> by_cases h2 : N <= 32#usize <;> simp_all [massert]

@[step]
theorem assert_n_spec {N : Std.Usize} (h : assert_n N = ok ()) : assert_n N ⦃ _ => 16 ≤ N.val ∧ N.val ≤ 32 ⦄ := by
  rw [h]; simp only [spec_ok]; exact assert_n_bounds h

@[step]
theorem merklize_loop0_spec {N : Std.Usize} (self : pubkey.WinternitzPubkey N) (buf : Array (Array Std.U8 32#usize) 34#usize)
    (i : Std.Usize) (hN : N.val ≤ 32) (hi : i.val ≤ N.val) :
    pubkey.WinternitzPubkey.merklize_safe_loop0 self buf i ⦃ _ => True ⦄ := by
  unfold pubkey.WinternitzPubkey.merklize_safe_loop0
  apply loop.spec_decr_nat (fun (p : Array (Array Std.U8 32#usize) 34#usize × Std.Usize) => N.val - p.2.val)
    (fun p => p.2.val ≤ N.val)
  · rintro ⟨b, j⟩ hinv
    unfold pubkey.WinternitzPubkey.merklize_safe_loop0.body sha256_model.hashv sha256_model.Hash.to_bytes
    step*
  · exact hi

@[step]
theorem merklize_inner_spec (buf : Array (Array Std.U8 32#usize) 34#usize) (n half j : Std.Usize)
    (hn : n.val ≤ 34) (hh : half.val = (n.val + 1) / 2) (hj : j.val ≤ half.val) :
    pubkey.WinternitzPubkey.merklize_safe_loop1_loop0 buf n half j ⦃ _ => True ⦄ := by
  unfold pubkey.WinternitzPubkey.merklize_safe_loop1_loop0
  apply loop.spec_decr_nat (fun (p : Array (Array Std.U8 32#usize) 34#usize × Std.Usize) => half.val - p.2.val)
    (fun p => p.2.val ≤ half.val)
  · rintro ⟨b, k⟩ hinv
    unfold pubkey.WinternitzPubkey.merklize_safe_loop1_loop0.body sha256_model.hashv sha256_model.Hash.to_bytes
    step*
    all_goals (split <;> step* <;> scalar_tac)
  · exact hj

@[step]
theorem merklize_outer_spec (buf : Array (Array Std.U8 32#usize) 34#usize) (n : Std.Usize) (hn : n.val ≤ 34) :
    pubkey.WinternitzPubkey.merklize_safe_loop1 buf n ⦃ _ => True ⦄ := by
  unfold pubkey.WinternitzPubkey.merklize_safe_loop1
  apply loop.spec_decr_nat (fun (p : Array (Array Std.U8 32#usize) 34#usize × Std.Usize) => p.2.val)
    (fun p => p.2.val ≤ 34)
  · rintro ⟨b, m⟩ hinv
    unfold pubkey.WinternitzPubkey.merklize_safe_loop1.body
    step*
    all_goals scalar_tac
  · exact hn

@[step]
theorem merklize_spec {N : Std.Usize} (self : pubkey.WinternitzPubkey N) (h : assert_n N = ok ()) :
    pubkey.WinternitzPubkey.merklize self ⦃ _ => True ⦄ := by
  unfold pubkey.WinternitzPubkey.merklize pubkey.WinternitzPubkey.merklize_safe sha256_model.hashv sha256_model.Hash.to_bytes
  step*

@[step]
theorem recover_loop_spec {N : Std.Usize} (self : signature.WinternitzSignature N) (hash1 : Array Std.U8 N)
    (pk : Array (Array Std.U8 32#usize) N) (cs : Std.U16) (i : Std.Usize) (hN : N.val ≤ 32) (hi : i.val ≤ N.val)
    (hcs : cs.val ≤ 255 * i.val) :
    signature.WinternitzSignature.recover_pubkey_prehashed_safe_loop self hash1 pk cs i
      ⦃ r => r.2.2.val ≤ 255 * 32 ⦄ := by
  unfold signature.WinternitzSignature.recover_pubkey_prehashed_safe_loop
  apply loop.spec_decr_nat (fun (p : Array (Array Std.U8 32#usize) N × Std.U16 × Std.Usize) => N.val - p.2.2.val)
    (fun p => p.2.2.val ≤ N.val ∧ p.2.1.val ≤ 255 * p.2.2.val)
  · rintro ⟨p, c, j⟩ ⟨hj, hc⟩
    unfold signature.WinternitzSignature.recover_pubkey_prehashed_safe_loop.body
    step*
    all_goals scalar_tac
  · exact ⟨hi, hcs⟩

@[step]
theorem recover_spec {N : Std.Usize} (self : signature.WinternitzSignature N) (hash1 : Array Std.U8 N)
    (h : assert_n N = ok ()) :
    signature.WinternitzSignature.recover_pubkey_prehashed self hash1 ⦃ _ => True ⦄ := by
  unfold signature.WinternitzSignature.recover_pubkey_prehashed signature.WinternitzSignature.recover_pubkey_prehashed_safe
    pubkey.WinternitzPubkey.new
  step*

theorem verify_prehashed_spec {N : Std.Usize} (self : signature.WinternitzSignature N) (hash1 : Array Std.U8 N)
    (root : pubkey.WinternitzRoot) (h : assert_n N = ok ()) :
    signature.WinternitzSignature.verify_prehashed self hash1 root ⦃ _ => True ⦄ := by
  unfold signature.WinternitzSignature.verify_prehashed pubkey.WinternitzRoot.Insts.CoreCmpPartialEqWinternitzRoot.eq
  step*

@[step]
theorem hash_spec (N : Std.Usize) (message : Slice (Slice Std.U8)) (h : assert_n N = ok ()) :
    hash N message ⦃ _ => True ⦄ := by
  unfold hash sha256_model.hashv sha256_model.Hash.to_bytes
  step*

theorem verify_spec {N : Std.Usize} (self : signature.WinternitzSignature N) (message : Slice (Slice Std.U8))
    (root : pubkey.WinternitzRoot) (h : assert_n N = ok ()) :
    signature.WinternitzSignature.verify self message root ⦃ _ => True ⦄ := by
  unfold signature.WinternitzSignature.verify signature.WinternitzSignature.recover_pubkey
    pubkey.WinternitzRoot.Insts.CoreCmpPartialEqWinternitzRoot.eq
  step*

end winterwallet_core

namespace UserProofs

theorem signature_WinternitzSignature_verify_prehashed_refines : CustomSpec.verify_prehashed_spec :=
  fun _ sig hash root h => winterwallet_core.verify_prehashed_spec sig hash root h

theorem signature_WinternitzSignature_verify_refines : CustomSpec.verify_spec :=
  fun _ sig message root h => winterwallet_core.verify_spec sig message root h

end UserProofs
