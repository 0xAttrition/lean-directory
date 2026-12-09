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

/-- On-chain state of a linear vesting vault: vesting runs from `startSlot` to `endSlot`, and nothing can be
claimed before `cliffSlot`. A valid schedule has `startSlot < endSlot` and `cliffSlot ≤ endSlot`. -/
structure TimeLockState where
  beneficiary : Pubkey
  authority : Pubkey
  totalAllocation : Nat
  claimed : Nat
  startSlot : Nat
  cliffSlot : Nat
  endSlot : Nat
  deriving Repr, DecidableEq

/-- Output of a successful vested token claim instruction. -/
structure ClaimResult where
  vault : TimeLockState
  paid : Nat
  deriving Repr, DecidableEq

/-- Allocation accrued linearly from `startSlot` to `endSlot`: zero up to `startSlot`, the full
allocation from `endSlot` on, `totalAllocation * (currentSlot - startSlot) / (endSlot - startSlot)` between. -/
def linearVested (v : TimeLockState) (currentSlot : Nat) : Nat :=
  if currentSlot ≤ v.startSlot then
    0
  else if v.endSlot ≤ currentSlot then
    v.totalAllocation
  else
    (v.totalAllocation * (currentSlot - v.startSlot)) / (v.endSlot - v.startSlot)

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

private theorem mul_div_le (t x d : Nat) (h : x ≤ d) : t * x / d ≤ t :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm d t]; exact Nat.mul_le_mul_left t h)

private theorem linearVested_le_total
    (v : TimeLockState) (currentSlot : Nat) :
    linearVested v currentSlot ≤ v.totalAllocation := by
  unfold linearVested
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · exact mul_div_le _ _ _ (by omega)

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

/-- For any valid schedule (`startSlot < endSlot`, `cliffSlot ≤ endSlot`), reaching `endSlot` vests 100% of `totalAllocation`. -/
theorem full_vest_at_end_slot
    (v : TimeLockState) (currentSlot : Nat)
    (hstart : v.startSlot < v.endSlot)
    (hschedule : v.cliffSlot ≤ v.endSlot)
    (hend : v.endSlot ≤ currentSlot) :
    vestedAt v currentSlot = v.totalAllocation := by
  have hnotlt : ¬(currentSlot < v.cliffSlot) := Nat.not_lt.mpr (Nat.le_trans hschedule hend)
  have hnotle : ¬(currentSlot ≤ v.startSlot) := by omega
  unfold vestedAt linearVested
  simp [hnotlt, hnotle, hend]

/-- Nothing vests up to and including `startSlot`, whatever the cliff or end slot. -/
theorem nothing_vests_before_start
    (v : TimeLockState) (currentSlot : Nat)
    (hbefore : currentSlot ≤ v.startSlot) :
    vestedAt v currentSlot = 0 := by
  unfold vestedAt linearVested
  simp [hbefore]

/-- Vesting never runs ahead of the linear schedule from `startSlot`: the vested amount times the
schedule length is at most `totalAllocation` times the slots elapsed since `startSlot`. -/
theorem vested_never_ahead_of_schedule
    (v : TimeLockState) (currentSlot : Nat) :
    vestedAt v currentSlot * (v.endSlot - v.startSlot) ≤
      v.totalAllocation * (currentSlot - v.startSlot) := by
  unfold vestedAt linearVested
  split
  · simp
  · split
    · simp
    · split
      · exact Nat.mul_le_mul_left _ (by omega)
      · exact Nat.div_mul_le_self _ _

/-- Claiming vested tokens never alters beneficiary, authority, allocation, or schedule bounds. -/
theorem claim_preserves_schedule
    (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat) (res : ClaimResult)
    (h : claim v signer currentSlot amount = some res) :
    res.vault.beneficiary = v.beneficiary ∧
    res.vault.authority = v.authority ∧
    res.vault.totalAllocation = v.totalAllocation ∧
    res.vault.startSlot = v.startSlot ∧
    res.vault.cliffSlot = v.cliffSlot ∧
    res.vault.endSlot = v.endSlot ∧
    res.vault.claimed = v.claimed + res.paid := by
  unfold claim at h
  split at h
  · injection h with hres
    rw [← hres]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases h

end VaultSpecs.TimeLockVault
