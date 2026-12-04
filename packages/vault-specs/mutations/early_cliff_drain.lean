-- Deliberate exploit mutation: early_cliff_drain
-- Bug: Drops the `currentSlot >= v.cliffSlot` guard in `claim`, allowing the beneficiary to withdraw linearly accrued tokens before the cliff unlocks.
-- Only difference from VaultSpecs/TimeLockVault.lean, one line:
--   was: if currentSlot >= v.cliffSlot && signer == v.beneficiary && v.claimed + amount <= linearVested v currentSlot then
--   now: if signer == v.beneficiary && v.claimed + amount <= linearVested v currentSlot then
-- Expected result: Lean 4 REJECTS `VaultSpecs.TimeLockVault.no_claim_before_cliff`.
-- END MUTATION HEADER
namespace VaultSpecs.TimeLockVault

/-- Solana public key modeled as a natural-number identifier. -/
abbrev Pubkey := Nat

/-- On-chain state of a linear vesting vault with a cliff unlock slot. -/
structure TimeLockState where
  beneficiary : Pubkey
  authority : Pubkey
  totalAllocation : Nat
  claimed : Nat
  cliffSlot : Nat
  endSlot : Nat
  deriving Repr, DecidableEq

/-- Output of a successful vested token claim instruction. -/
structure ClaimResult where
  vault : TimeLockState
  paid : Nat
  deriving Repr, DecidableEq

/-- Linearly accrued allocation between slot 0 and `endSlot`, capped at `totalAllocation`. -/
def linearVested (v : TimeLockState) (currentSlot : Nat) : Nat :=
  if v.endSlot ≤ currentSlot then
    v.totalAllocation
  else
    (v.totalAllocation * currentSlot) / v.endSlot

/-- Total tokens vested at `currentSlot`: strictly zero before `cliffSlot`, then `linearVested`. -/
def vestedAt (v : TimeLockState) (currentSlot : Nat) : Nat :=
  if currentSlot < v.cliffSlot then
    0
  else
    linearVested v currentSlot

/-- Beneficiary-gated claim requiring cliff unlock and staying within vested allocation. -/
def claim (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat) : Option ClaimResult :=
  if signer == v.beneficiary && v.claimed + amount <= linearVested v currentSlot then
    some {
      vault := { v with claimed := v.claimed + amount }
      paid := amount
    }
  else
    none

private theorem linearVested_le_total
    (v : TimeLockState) (currentSlot : Nat) :
    linearVested v currentSlot ≤ v.totalAllocation := by
  unfold linearVested
  split
  · exact Nat.le_refl _
  · rename_i hlt
    have hlt' : currentSlot < v.endSlot := Nat.lt_of_not_ge hlt
    have hpos : 0 < v.endSlot := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt'
    have hmul : v.totalAllocation * currentSlot ≤ v.totalAllocation * v.endSlot :=
      Nat.mul_le_mul_left v.totalAllocation (Nat.le_of_lt hlt')
    have hdiv : (v.totalAllocation * currentSlot) / v.endSlot ≤
        (v.totalAllocation * v.endSlot) / v.endSlot :=
      Nat.div_le_div_right hmul
    rwa [Nat.mul_div_cancel v.totalAllocation hpos] at hdiv

/-- Before `cliffSlot`, every claim attempt is rejected regardless of signer or amount. -/
theorem no_claim_before_cliff
    (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat)
    (hbefore : currentSlot < v.cliffSlot) :
    claim v signer currentSlot amount = none := by
  unfold claim
  have hnotge : ¬(v.cliffSlot ≤ currentSlot) := Nat.not_le.mpr hbefore
  simp [hnotge]

/-- The vested balance at any slot never exceeds `totalAllocation`. -/
theorem vested_bounded_by_total
    (v : TimeLockState) (currentSlot : Nat) :
    vestedAt v currentSlot ≤ v.totalAllocation := by
  unfold vestedAt
  split
  · exact Nat.zero_le _
  · exact linearVested_le_total v currentSlot

/-- Every successful claim must be signed by `vault.beneficiary`. -/
theorem claim_requires_beneficiary
    (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat) (res : ClaimResult)
    (h : claim v signer currentSlot amount = some res) :
    signer = v.beneficiary := by
  unfold claim at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    exact hcond.1.2
  · cases h

/-- After any successful claim, cumulative claimed tokens never exceed `vestedAt` or `totalAllocation`. -/
theorem claimed_never_exceeds_vested
    (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat) (res : ClaimResult)
    (h : claim v signer currentSlot amount = some res) :
    res.vault.claimed ≤ vestedAt v currentSlot ∧ res.vault.claimed ≤ v.totalAllocation := by
  unfold claim at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    injection h with hres
    rw [← hres]
    dsimp only []
    have hnotlt : ¬(currentSlot < v.cliffSlot) := Nat.not_lt.mpr hcond.1.1
    have hvest : vestedAt v currentSlot = linearVested v currentSlot := by
      unfold vestedAt
      simp [hnotlt]
    rw [hvest]
    exact ⟨hcond.2, Nat.le_trans hcond.2 (linearVested_le_total v currentSlot)⟩
  · cases h

/-- For any valid schedule (`cliffSlot ≤ endSlot`), reaching `endSlot` vests 100% of `totalAllocation`. -/
theorem full_vest_at_end_slot
    (v : TimeLockState) (currentSlot : Nat)
    (hschedule : v.cliffSlot ≤ v.endSlot)
    (hend : v.endSlot ≤ currentSlot) :
    vestedAt v currentSlot = v.totalAllocation := by
  have hnotlt : ¬(currentSlot < v.cliffSlot) := Nat.not_lt.mpr (Nat.le_trans hschedule hend)
  unfold vestedAt linearVested
  simp [hnotlt, hend]

/-- Claiming vested tokens never alters beneficiary, authority, allocation, or schedule bounds. -/
theorem claim_preserves_schedule
    (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat) (res : ClaimResult)
    (h : claim v signer currentSlot amount = some res) :
    res.vault.beneficiary = v.beneficiary ∧
    res.vault.authority = v.authority ∧
    res.vault.totalAllocation = v.totalAllocation ∧
    res.vault.cliffSlot = v.cliffSlot ∧
    res.vault.endSlot = v.endSlot ∧
    res.vault.claimed = v.claimed + res.paid := by
  unfold claim at h
  split at h
  · injection h with hres
    rw [← hres]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

end VaultSpecs.TimeLockVault
