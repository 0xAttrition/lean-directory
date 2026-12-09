import MintProof.Layout

namespace MintProof

/-- Anchor account discriminator for pump.fun `BondingCurve` (`sha256("account:BondingCurve")[0..8]`). -/
def bondingCurveDiscriminator : List UInt8 :=
  [23, 183, 248, 55, 96, 216, 172, 96]

/-- Minimum byte length of a pump.fun `BondingCurve` account with `creator` pubkey (81 bytes). -/
def bondingCurveMinSize : Nat := 81

/-- Decoded pump.fun `BondingCurve` account layout. -/
structure BondingCurve where
  virtualTokenReserves : UInt64
  virtualSolReserves : UInt64
  realTokenReserves : UInt64
  realSolReserves : UInt64
  tokenTotalSupply : UInt64
  completeRaw : UInt8
  complete : Bool
  creator : ByteArray
  deriving BEq

/--
Decode a pump.fun `BondingCurve` account from raw account bytes.
Exact byte offsets:
- `0..7`: Anchor discriminator `[23, 183, 248, 55, 96, 216, 172, 96]`
- `8..15`: `virtualTokenReserves` (u64 LE)
- `16..23`: `virtualSolReserves` (u64 LE)
- `24..31`: `realTokenReserves` (u64 LE)
- `32..39`: `realSolReserves` (u64 LE)
- `40..47`: `tokenTotalSupply` (u64 LE)
- `48`: `complete` (u8; 0 = active bonding curve, non-zero = graduated)
- `49..80`: `creator` (32 bytes)
-/
def decodeBondingCurve (bytes : ByteArray) : Option BondingCurve :=
  if bytes.size < bondingCurveMinSize then
    none
  else if !bytesMatchAt bytes 0 bondingCurveDiscriminator then
    none
  else do
    let virtualTokenReserves ← readU64LE bytes 8
    let virtualSolReserves ← readU64LE bytes 16
    let realTokenReserves ← readU64LE bytes 24
    let realSolReserves ← readU64LE bytes 32
    let tokenTotalSupply ← readU64LE bytes 40
    let completeRaw ← readU8 bytes 48
    let creator ← readBytes bytes 49 32
    pure {
      virtualTokenReserves
      virtualSolReserves
      realTokenReserves
      realSolReserves
      tokenTotalSupply
      completeRaw
      complete := completeRaw != 0
      creator
    }

/-- Whether a bonding curve has graduated (`complete = true`). -/
def isCurveComplete (c : BondingCurve) : Bool :=
  c.complete

/-- Whether an active (non-graduated) bonding curve holds strictly positive trade reserves. -/
def hasActiveReserves (c : BondingCurve) : Bool :=
  (!c.complete)
    && (c.virtualTokenReserves > 0)
    && (c.virtualSolReserves > 0)
    && (c.realTokenReserves > 0)

/-- Whether token total supply is positive and bounds remaining real token reserves. -/
def hasValidSupply (c : BondingCurve) : Bool :=
  (c.tokenTotalSupply > 0) && (c.realTokenReserves ≤ c.tokenTotalSupply)

/-- Proposition: a bonding curve can accept bonding-curve trades. -/
def canBondingTrade (c : BondingCurve) : Prop :=
  c.complete = false
    ∧ c.virtualTokenReserves.toNat > 0
    ∧ c.virtualSolReserves.toNat > 0
    ∧ c.realTokenReserves.toNat > 0

/--
Abstract bonding-curve buy transition.
Once `complete = true` (graduated to AMM), reserves are insufficient, or adding `solIn`
would overflow a u64 SOL reserve, bonding-curve buys are rejected and leave `c` unchanged.
-/
def applyBondingBuy (c : BondingCurve) (solIn tokenOut : UInt64) : BondingCurve :=
  if !c.complete && tokenOut ≤ c.realTokenReserves && tokenOut ≤ c.virtualTokenReserves
      && decide (c.virtualSolReserves.toNat + solIn.toNat < UInt64.size)
      && decide (c.realSolReserves.toNat + solIn.toNat < UInt64.size) then
    { c with
      virtualSolReserves := c.virtualSolReserves + solIn
      realSolReserves := c.realSolReserves + solIn
      virtualTokenReserves := c.virtualTokenReserves - tokenOut
      realTokenReserves := c.realTokenReserves - tokenOut
    }
  else
    c

/-- Combined bonding curve structural safety predicate. -/
def isCurveSafe (c : BondingCurve) : Bool :=
  hasValidSupply c && (c.complete || hasActiveReserves c)

/--
Theorem: Every successfully decoded `BondingCurve` sets `complete = true`
iff raw byte 48 (`completeRaw`) is non-zero.
-/
theorem curve_complete_iff (bytes : ByteArray) (c : BondingCurve)
    (h : decodeBondingCurve bytes = some c) :
    c.complete = true ↔ c.completeRaw ≠ 0 := by
  unfold decodeBondingCurve at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · simp only [Bind.bind, Option.bind, Pure.pure] at h
      cases h0 : readU64LE bytes 8 with
      | none => rw [h0] at h; contradiction
      | some vTok =>
        rw [h0] at h
        cases h1 : readU64LE bytes 16 with
        | none => rw [h1] at h; contradiction
        | some vSol =>
          rw [h1] at h
          cases h2 : readU64LE bytes 24 with
          | none => rw [h2] at h; contradiction
          | some rTok =>
            rw [h2] at h
            cases h3 : readU64LE bytes 32 with
            | none => rw [h3] at h; contradiction
            | some rSol =>
              rw [h3] at h
              cases h4 : readU64LE bytes 40 with
              | none => rw [h4] at h; contradiction
              | some tot =>
                rw [h4] at h
                cases h5 : readU8 bytes 48 with
                | none => rw [h5] at h; contradiction
                | some compRaw =>
                  rw [h5] at h
                  cases h6 : readBytes bytes 49 32 with
                  | none => rw [h6] at h; contradiction
                  | some cr =>
                    rw [h6] at h
                    injection h with hEq
                    subst hEq
                    simp

/--
Theorem: Every successfully decoded `BondingCurve` comes from at least 81 bytes
and carries a 32-byte `creator` public key.
-/
theorem curve_decoded_layout_valid (bytes : ByteArray) (c : BondingCurve)
    (h : decodeBondingCurve bytes = some c) :
    bytes.size ≥ bondingCurveMinSize ∧ c.creator.size = 32 := by
  unfold decodeBondingCurve at h
  split at h
  · contradiction
  · rename_i hge
    split at h
    · contradiction
    · simp only [Bind.bind, Option.bind, Pure.pure] at h
      cases h0 : readU64LE bytes 8 with
      | none => rw [h0] at h; contradiction
      | some vTok =>
        rw [h0] at h
        cases h1 : readU64LE bytes 16 with
        | none => rw [h1] at h; contradiction
        | some vSol =>
          rw [h1] at h
          cases h2 : readU64LE bytes 24 with
          | none => rw [h2] at h; contradiction
          | some rTok =>
            rw [h2] at h
            cases h3 : readU64LE bytes 32 with
            | none => rw [h3] at h; contradiction
            | some rSol =>
              rw [h3] at h
              cases h4 : readU64LE bytes 40 with
              | none => rw [h4] at h; contradiction
              | some tot =>
                rw [h4] at h
                cases h5 : readU8 bytes 48 with
                | none => rw [h5] at h; contradiction
                | some compRaw =>
                  rw [h5] at h
                  cases h6 : readBytes bytes 49 32 with
                  | none => rw [h6] at h; contradiction
                  | some cr =>
                    rw [h6] at h
                    injection h with hEq
                    subst hEq
                    exact ⟨by omega, readBytes_size h6⟩

/--
Theorem: An active bonding curve (`hasActiveReserves = true`) is not complete,
has strictly positive virtual/real reserves, and satisfies `canBondingTrade`.
-/
theorem curve_active_has_reserves (c : BondingCurve) (h : hasActiveReserves c = true) :
    c.complete = false ∧
    c.virtualTokenReserves.toNat > 0 ∧
    c.virtualSolReserves.toNat > 0 ∧
    c.realTokenReserves.toNat > 0 ∧
    canBondingTrade c := by
  unfold hasActiveReserves at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  have hComp : c.complete = false := h.1.1.1
  have hVTok : c.virtualTokenReserves.toNat > 0 := by
    have := h.1.1.2
    exact UInt64.lt_iff_toNat_lt.mp this
  have hVSol : c.virtualSolReserves.toNat > 0 := by
    have := h.1.2
    exact UInt64.lt_iff_toNat_lt.mp this
  have hRTok : c.realTokenReserves.toNat > 0 := by
    have := h.2
    exact UInt64.lt_iff_toNat_lt.mp this
  exact ⟨hComp, hVTok, hVSol, hRTok, ⟨hComp, hVTok, hVSol, hRTok⟩⟩

/--
Theorem: `hasValidSupply` guarantees strictly positive total supply and that
remaining `realTokenReserves` never exceeds `tokenTotalSupply`.
-/
theorem curve_supply_positive_valid (c : BondingCurve) (h : hasValidSupply c = true) :
    c.tokenTotalSupply.toNat > 0 ∧
    c.realTokenReserves.toNat ≤ c.tokenTotalSupply.toNat := by
  unfold hasValidSupply at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨UInt64.lt_iff_toNat_lt.mp h.1, UInt64.le_iff_toNat_le.mp h.2⟩

/--
Theorem: Once graduated (`complete = true`), no bonding-curve trade is allowed
and `applyBondingBuy` is a strict no-op.
-/
theorem curve_graduated_no_bonding_trades (c : BondingCurve) (h : c.complete = true)
    (solIn tokenOut : UInt64) :
    ¬ canBondingTrade c ∧ applyBondingBuy c solIn tokenOut = c := by
  constructor
  · intro hTrade
    have hFalse := hTrade.1
    rw [h] at hFalse
    contradiction
  · unfold applyBondingBuy
    simp [h]

/--
Theorem: Soundness of `isCurveSafe`: a safe curve has valid positive supply
and is either graduated or actively tradable with positive reserves.
-/
theorem curve_safe_sound (c : BondingCurve) (h : isCurveSafe c = true) :
    c.tokenTotalSupply.toNat > 0 ∧
    c.realTokenReserves.toNat ≤ c.tokenTotalSupply.toNat ∧
    (c.complete = true ∨ canBondingTrade c) := by
  unfold isCurveSafe at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have hSup := curve_supply_positive_valid c h.1
  refine ⟨hSup.1, hSup.2, ?_⟩
  cases h.2 with
  | inl hComp => exact Or.inl hComp
  | inr hAct => exact Or.inr (curve_active_has_reserves c hAct).2.2.2.2

end MintProof
