-- Deliberate exploit mutation: leak_rounding_dust
-- Bug: FeeSplitter.split drops integer-division remainder dust instead of routing it to treasury.
-- Expected result: Lean 4 kernel REJECTS `split_conserves_lamports`.

namespace VaultSpecs.Mutations.LeakRoundingDust

def BPS_DENOM : Nat := 10000

structure SplitterState where
  treasuryBps : Nat
  creatorBps : Nat
  pool : Nat
  treasury : Nat
  creator : Nat
  deriving Repr, DecidableEq

-- MUTATED: omits `+ dust` from `treasury`, permanently burning 1 lamport on non-divisible pools
def split (s : SplitterState) : Option SplitterState :=
  if s.treasuryBps + s.creatorBps == BPS_DENOM then
    let treasuryBase := (s.pool * s.treasuryBps) / BPS_DENOM
    let creatorShare := (s.pool * s.creatorBps) / BPS_DENOM
    some {
      s with
      pool := 0
      treasury := s.treasury + treasuryBase
      creator := s.creator + creatorShare
    }
  else
    none

theorem split_conserves_lamports
    (s next : SplitterState)
    (h : split s = some next) :
    next.pool + next.treasury + next.creator = s.pool + s.treasury + s.creator := by
  unfold split at h
  split at h
  · rename_i hcond
    have hsum : s.treasuryBps + s.creatorBps = BPS_DENOM := beq_iff_eq.mp hcond
    injection h with hnext
    rw [← hnext]
    dsimp only [BPS_DENOM] at hsum ⊢
    omega
  · cases h

end VaultSpecs.Mutations.LeakRoundingDust
