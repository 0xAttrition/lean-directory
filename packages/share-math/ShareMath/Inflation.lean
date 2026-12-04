import ShareMath.Traces

/-!
# ShareMath.Inflation

First-depositor (donation) inflation attacks.

What is proven:
* `first_depositor_attack_no_profit`: with `vAssets = 1`, `vShares = offset ≥ 1`, from an empty vault,
  the sequence attacker deposit, attacker donation, one victim deposit (accepted with any share count,
  or rejected), attacker redeems everything, never pays the attacker more than it put in.
* `multi_victim_zero_share_rejected_no_profit`: any number of victim deposits that would round to
  0 shares are rejected and leave the vault exactly as it was (this blocks Astra's 6-victim sequence).
* `zero_offset_inflation_attack_witness`: in an externally bootstrapped classic vault (no virtual offsets),
  the single-victim attack is profitable even with zero-share rejection. The bootstrap is assumed: with
  zero offsets this library's `deposit (emptyVault 0 0) a` mints 0 shares and is rejected, so the witness
  starts from the state a classic vault reaches after minting its first deposit 1:1, `⟨1, 1, 0, 0⟩`.

What is not proven, and is false: a general "no profit" statement for many victims who each receive at
least 1 share. Each such victim loses less than the price of one share (`deposit_loss_lt_one_share`),
and an attacker holding most of the supply collects most of those losses. The second `example` below is a
concrete profitable trace against the protected vault with `offset = 1`. Depositors need a
minimum-shares (slippage) check to bound that loss.
-/

namespace ShareMath

/-- Single-victim first-depositor attack is unprofitable with a virtual offset. From an empty vault with
`vAssets = 1` and `vShares = offset ≥ 1`: the attacker deposits `a0` (receiving `s0` shares), donates `d`,
a victim deposits `vic` (accepted with any positive share count, or rejected if it would mint 0),
and the attacker redeems all `s0` shares. The attacker's payout is at most `a0 + d`. -/
theorem first_depositor_attack_no_profit (offset a0 d vic s0 out : Nat) (v1 v4 : Vault)
    (hoff : 1 ≤ offset)
    (h1 : deposit (emptyVault 1 offset) a0 = some (v1, s0))
    (h4 : redeem (applyOp (applyOp v1 (.donate d)) (.deposit vic)) s0 = some (v4, out)) :
    out ≤ a0 + d := by
  unfold deposit emptyVault at h1
  dsimp only at h1
  split at h1
  · cases h1
  · injection h1 with h1
    injection h1 with hv1 hs0
    subst hv1; subst hs0
    simp only [previewDeposit, mulDivFloor, Nat.zero_add, Nat.div_one] at h4 ⊢
    have hD : (a0 + d + 1) * 1 ≤ (a0 + d + 1) * offset := Nat.mul_le_mul_left _ hoff
    have hv : vic * 1 ≤ vic * offset := Nat.mul_le_mul_left _ hoff
    simp only [applyOp] at h4
    split at h4
    · rename_i r hdep
      unfold deposit at hdep
      dsimp only at hdep
      split at hdep
      · cases hdep
      · injection hdep with hdep
        subst hdep
        unfold redeem at h4
        dsimp only at h4
        split at h4
        · injection h4 with h4
          injection h4 with _ hout
          subst hout
          simp only [previewDeposit, previewRedeem, mulDivFloor] at *
          have hfl := Nat.lt_mul_div_succ (vic * (a0 * offset + offset)) (show 0 < a0 + d + 1 by omega)
          generalize vic * (a0 * offset + offset) / (a0 + d + 1) = sv at *
          have : a0 * offset * (a0 + d + vic + 1) / (a0 * offset + sv + offset) < a0 + d + 1 := by
            apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
            grind
          grind
        · cases h4
    · unfold redeem at h4
      dsimp only at h4
      split at h4
      · rename_i hc
        injection h4 with h4
        injection h4 with _ hout
        subst hout
        exact hc.2
      · cases h4

/-- Any number of victim deposits that would each mint 0 shares are all rejected and leave the vault
unchanged, so they transfer nothing to existing shareholders. -/
theorem multi_victim_zero_share_rejected_no_profit (v : Vault) (victims : List Nat)
    (hzero : ∀ x ∈ victims, previewDeposit x v.totalAssets v.totalShares v.vAssets v.vShares = 0) :
    runOps v (victims.map VaultOp.deposit) = v := by
  induction victims with
  | nil => rfl
  | cons x rest ih =>
    have hx := zero_share_deposit_rejected v x (hzero x (List.mem_cons_self ..))
    have hrest := ih (fun y hy => hzero y (List.mem_cons_of_mem _ hy))
    simp only [runOps, List.map, List.foldl, applyOp, hx] at hrest ⊢
    exact hrest

/-- Externally bootstrapped classic vault (no virtual offsets). The starting state `⟨1, 1, 0, 0⟩` is
assumed: it is what a classic vault holds after minting a first deposit of 1 asset 1:1 through a bootstrap
rule outside this library (here `deposit (emptyVault 0 0) 1` returns `none`). From that state, a donation
of 3 and a victim deposit of 7 (which mints 1 share, not 0) let the attacker's 1 share redeem for 5,
more than the 4 it put in, even with zero-share rejection. -/
theorem zero_offset_inflation_attack_witness :
    applyOp (⟨1, 1, 0, 0⟩ : Vault) (.donate 3) = ⟨4, 1, 0, 0⟩ ∧
    deposit ⟨4, 1, 0, 0⟩ 7 = some (⟨11, 2, 0, 0⟩, 1) ∧
    redeem ⟨11, 2, 0, 0⟩ 1 = some (⟨6, 1, 0, 0⟩, 5) ∧
    5 > 1 + 3 := by
  refine ⟨rfl, rfl, rfl, by decide⟩

/-- Astra's sequence against the protected vault (`vAssets = vShares = 1`): attacker deposits 1 and donates 3,
six victims each try to deposit 1, every one is rejected, and the attacker redeems its 1 share for 2 (it put in 4). -/
example :
    runOps (emptyVault 1 1) [.deposit 1, .donate 3] = ⟨4, 1, 1, 1⟩ ∧
    runOps ⟨4, 1, 1, 1⟩ (List.replicate 6 (.deposit 1)) = ⟨4, 1, 1, 1⟩ ∧
    redeem ⟨4, 1, 1, 1⟩ 1 = some (⟨2, 0, 1, 1⟩, 2) :=
  ⟨rfl, rfl, rfl⟩

/-- Documented limit: the protected vault with `offset = 1` is still exploitable by victims who each get
1 share at a large rounding loss. Attacker deposits 2 and donates 1 (cost 3); victims deposit 2, 2, 3, 3
and each receive 1 share; the attacker's 2 shares redeem for 4. -/
example :
    runOps (emptyVault 1 1) [.deposit 2, .donate 1, .deposit 2, .deposit 2, .deposit 3, .deposit 3] =
      ⟨13, 6, 1, 1⟩ ∧
    redeem ⟨13, 6, 1, 1⟩ 2 = some (⟨9, 4, 1, 1⟩, 4) :=
  ⟨rfl, rfl⟩

end ShareMath
