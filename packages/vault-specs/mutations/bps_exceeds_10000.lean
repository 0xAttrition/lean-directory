-- Deliberate exploit mutation: bps_exceeds_10000
-- Bug: Checks each basis-point weight <= 10,000 individually instead of requiring `treasuryBps + creatorBps == 10000`, allowing splits up to 20,000 bps (200%).
-- Only difference from VaultSpecs/FeeSplitter.lean, one line:
--   was: if s.treasuryBps + s.creatorBps == BPS_DENOM then
--   now: if s.treasuryBps <= BPS_DENOM && s.creatorBps <= BPS_DENOM then
-- Expected result: Lean 4 REJECTS `VaultSpecs.FeeSplitter.split_bps_sum_valid`.
-- END MUTATION HEADER
namespace VaultSpecs.FeeSplitter

/-- Basis-point denominator (100% = 10,000 bps). -/
def BPS_DENOM : Nat := 10000

/-- On-chain state of a two-way atomic basis-point fee splitter. -/
structure SplitterState where
  treasuryBps : Nat
  creatorBps : Nat
  pool : Nat
  treasury : Nat
  creator : Nat
  deriving Repr, DecidableEq

/-- Integer floor division of two parts whose weights sum to `BPS_DENOM` never exceeds `pool`. -/
private theorem floor_shares_le_pool
    (pool tBps cBps : Nat)
    (hsum : tBps + cBps = BPS_DENOM) :
    (pool * tBps) / BPS_DENOM + (pool * cBps) / BPS_DENOM ≤ pool := by
  have hpos : 0 < BPS_DENOM := by decide
  have h1 : BPS_DENOM * ((pool * tBps) / BPS_DENOM) ≤ pool * tBps :=
    Nat.mul_div_le (pool * tBps) BPS_DENOM
  have h2 : BPS_DENOM * ((pool * cBps) / BPS_DENOM) ≤ pool * cBps :=
    Nat.mul_div_le (pool * cBps) BPS_DENOM
  have hmul :
      BPS_DENOM * ((pool * tBps) / BPS_DENOM + (pool * cBps) / BPS_DENOM) ≤
        BPS_DENOM * pool := by
    calc
      BPS_DENOM * ((pool * tBps) / BPS_DENOM + (pool * cBps) / BPS_DENOM)
          = BPS_DENOM * ((pool * tBps) / BPS_DENOM) + BPS_DENOM * ((pool * cBps) / BPS_DENOM) :=
            Nat.mul_add _ _ _
      _ ≤ pool * tBps + pool * cBps := Nat.add_le_add h1 h2
      _ = pool * (tBps + cBps) := (Nat.mul_add pool tBps cBps).symm
      _ = pool * BPS_DENOM := by rw [hsum]
      _ = BPS_DENOM * pool := Nat.mul_comm pool BPS_DENOM
  exact Nat.le_of_mul_le_mul_left hmul hpos

/-- Atomically splits `pool` into treasury and creator accounts, routing integer-division dust to treasury. -/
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

/-- A split succeeds only when basis points sum to exactly 10,000. -/
theorem split_bps_sum_valid
    (s next : SplitterState)
    (h : split s = some next) :
    s.treasuryBps + s.creatorBps = BPS_DENOM := by
  unfold split at h
  split at h
  · rename_i hcond
    exact beq_iff_eq.mp hcond
  · cases h

/-- Base floor payouts to treasury and creator never exceed the input pool. -/
theorem split_never_overpays
    (s next : SplitterState)
    (h : split s = some next) :
    (s.pool * s.treasuryBps) / BPS_DENOM + (s.pool * s.creatorBps) / BPS_DENOM ≤ s.pool := by
  have hsum := split_bps_sum_valid s next h
  exact floor_shares_le_pool s.pool s.treasuryBps s.creatorBps hsum

/-- Every lamport in the pool is conserved across treasury (including rounding dust) and creator. -/
theorem split_conserves_lamports
    (s next : SplitterState)
    (h : split s = some next) :
    next.pool + next.treasury + next.creator = s.pool + s.treasury + s.creator := by
  have hle := split_never_overpays s next h
  unfold split at h
  split at h
  · injection h with hnext
    rw [← hnext]
    dsimp only []
    generalize (s.pool * s.treasuryBps) / BPS_DENOM = tb at hle ⊢
    generalize (s.pool * s.creatorBps) / BPS_DENOM = cs at hle ⊢
    omega
  · cases h

/-- Splitting an empty pool with valid basis points leaves the state unchanged. -/
theorem zero_pool_noop
    (s : SplitterState)
    (hbps : s.treasuryBps + s.creatorBps = BPS_DENOM)
    (hzero : s.pool = 0) :
    split s = some s := by
  unfold split
  have hcond : (s.treasuryBps + s.creatorBps == BPS_DENOM) = true := beq_iff_eq.mpr hbps
  cases s with
  | mk treasuryBps creatorBps pool treasury creator =>
    dsimp at hzero hcond
    subst hzero
    simp [hcond]

/-- A successful split drains the staging pool to zero and never reduces either recipient balance. -/
theorem split_empties_pool
    (s next : SplitterState)
    (h : split s = some next) :
    next.pool = 0 ∧ s.treasury ≤ next.treasury ∧ s.creator ≤ next.creator := by
  unfold split at h
  split at h
  · injection h with hnext
    rw [← hnext]
    exact ⟨rfl, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _), Nat.le_add_right _ _⟩
  · cases h

/-- Deposit an incoming fee batch into the staging pool and immediately run `split`. -/
def splitRound (s : SplitterState) (incoming : Nat) : Option SplitterState :=
  split { s with pool := s.pool + incoming }

/-- Execute a sequence of fee-collection rounds, stopping with `none` if any round has invalid bps. -/
def runSplitRounds : SplitterState → List Nat → Option SplitterState
  | s, [] => some s
  | s, incoming :: rest =>
      match splitRound s incoming with
      | some next => runSplitRounds next rest
      | none => none

/-- Sum of all incoming fee batches across a list of rounds. -/
def sumIncoming : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumIncoming xs

/-- Multi-round fee splitting conserves every lamport across an arbitrary number of fee batches. -/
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
          have hstep := split_conserves_lamports { s with pool := s.pool + incoming } mid hround
          have htail := ih mid h
          unfold sumIncoming
          dsimp only [] at hstep
          omega

end VaultSpecs.FeeSplitter
