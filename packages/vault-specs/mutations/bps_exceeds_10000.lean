-- Deliberate exploit mutation: bps_exceeds_10000
-- Bug: FeeSplitter.split checks each bps <= 10000 individually instead of `treasuryBps + creatorBps == 10000`.
-- Expected result: Lean 4 kernel REJECTS `split_bps_sum_valid`.

namespace VaultSpecs.Mutations.BpsExceeds10000

def BPS_DENOM : Nat := 10000

structure SplitterState where
  treasuryBps : Nat
  creatorBps : Nat
  pool : Nat
  treasury : Nat
  creator : Nat
  deriving Repr, DecidableEq

-- MUTATED: checks individual bounds instead of exact sum == BPS_DENOM (allows e.g. 6000 + 6000 = 12000)
def split (s : SplitterState) : Option SplitterState :=
  if s.treasuryBps <= BPS_DENOM && s.creatorBps <= BPS_DENOM then
    let treasuryBase := (s.pool * s.treasuryBps) / BPS_DENOM
    let creatorShare := (s.pool * s.creatorBps) / BPS_DENOM
    let dust := s.pool - (treasuryBase + creatorShare)
    some {
      s with
      pool := 0
      treasury := s.treasury + treasuryBase + dust
      creator := s.creator + creatorShare
    }
  else
    none

theorem split_bps_sum_valid
    (s next : SplitterState)
    (h : split s = some next) :
    s.treasuryBps + s.creatorBps = BPS_DENOM := by
  unfold split at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, BPS_DENOM] at hcond ⊢
    omega
  · cases h

end VaultSpecs.Mutations.BpsExceeds10000
