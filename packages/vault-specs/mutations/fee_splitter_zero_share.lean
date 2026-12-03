-- Deliberate exploit mutation: fee_splitter_zero_share
-- Bug: FeeSplitter.split drops `creatorShare` when updating `creator`, paying zero share to creator and breaking multi-round conservation.
-- Expected result: Lean 4 kernel REJECTS `split_multi_round_conserves_lamports`.

namespace VaultSpecs.Mutations.FeeSplitterZeroShare

def BPS_DENOM : Nat := 10000

structure SplitterState where
  treasuryBps : Nat
  creatorBps : Nat
  pool : Nat
  treasury : Nat
  creator : Nat
  deriving Repr, DecidableEq

-- MUTATED: omits `+ creatorShare` when crediting `creator`, dropping the creator share to zero
def split (s : SplitterState) : Option SplitterState :=
  if s.treasuryBps + s.creatorBps == BPS_DENOM then
    let treasuryBase := (s.pool * s.treasuryBps) / BPS_DENOM
    let creatorShare := (s.pool * s.creatorBps) / BPS_DENOM
    let dust := s.pool - (treasuryBase + creatorShare)
    some {
      s with
      pool := 0
      treasury := s.treasury + treasuryBase + dust
      creator := s.creator
    }
  else
    none

def splitRound (s : SplitterState) (incoming : Nat) : Option SplitterState :=
  split { s with pool := s.pool + incoming }

def runSplitRounds : SplitterState → List Nat → Option SplitterState
  | s, [] => some s
  | s, incoming :: rest =>
      match splitRound s incoming with
      | some next => runSplitRounds next rest
      | none => none

def sumIncoming : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumIncoming xs

theorem split_multi_round_conserves_lamports
    (s final : SplitterState) (batches : List Nat)
    (h : runSplitRounds s batches = some final) :
    final.pool + final.treasury + final.creator =
      s.pool + s.treasury + s.creator + sumIncoming batches := by
  induction batches generalizing s with
  | nil =>
      unfold runSplitRounds at h
      injection h with hf
      rw [← hf]
      unfold sumIncoming
      omega
  | cons incoming rest ih =>
      unfold runSplitRounds at h
      cases hround : splitRound s incoming with
      | none =>
          rw [hround] at h
          cases h
      | some mid =>
          rw [hround] at h
          have htail := ih mid h
          unfold splitRound split at hround
          split at hround
          · rename_i hcond
            have hsum : s.treasuryBps + s.creatorBps = BPS_DENOM := beq_iff_eq.mp hcond
            injection hround with hmid
            rw [← hmid] at htail
            dsimp only [BPS_DENOM] at hsum htail ⊢
            unfold sumIncoming
            omega
          · cases hround

end VaultSpecs.Mutations.FeeSplitterZeroShare
