import MintProof.Layout

namespace MintProof

/-!
Model of the Token-2022 `TransferFeeConfig` extension (TLV type 1), following
`solana-program/token-2022` `interface/src/extension/transfer_fee/mod.rs`
(`TransferFee::calculate_fee`, `TransferFeeConfig::get_epoch_fee`) and the
`SetTransferFee` processor rule (older := newer once newer's epoch has started;
newer := new fee from `current_epoch.saturating_add(2)`).
-/

/-- Byte size of the `TransferFeeConfig` TLV payload. -/
def transferFeeConfigSize : Nat := 108

/-- `MAX_FEE_BASIS_POINTS` (100% = 10,000 bps). -/
def maxFeeBasisPoints : Nat := 10000

/-- One fee schedule entry: `epoch` u64, `maximum_fee` u64, `transfer_fee_basis_points` u16. -/
structure TransferFee where
  epoch : UInt64
  maximumFee : UInt64
  transferFeeBps : UInt16
  deriving BEq, DecidableEq

/-- Decoded `TransferFeeConfig` (authorities are `MaybeNull` pubkeys: all-zero = none). -/
structure TransferFeeConfig where
  transferFeeConfigAuthority : ByteArray
  withdrawWithheldAuthority : ByteArray
  withheldAmount : UInt64
  olderTransferFee : TransferFee
  newerTransferFee : TransferFee

/-- An all-zero 32-byte `MaybeNull<Pubkey>` means the authority is absent (revoked). -/
def isZeroPubkey (k : ByteArray) : Bool :=
  k.data.all (· == 0)

/-- Read a 18-byte `TransferFee` at `off`. -/
def readTransferFee (bytes : ByteArray) (off : Nat) : Option TransferFee := do
  let epoch ← readU64LE bytes off
  let maximumFee ← readU64LE bytes (off + 8)
  let transferFeeBps ← readU16LE bytes (off + 16)
  pure { epoch, maximumFee, transferFeeBps }

/--
Decode a `TransferFeeConfig` TLV payload. Exact byte offsets:
- `0..31`: `transferFeeConfigAuthority`
- `32..63`: `withdrawWithheldAuthority`
- `64..71`: `withheldAmount` (u64 LE)
- `72..89`: `olderTransferFee` (`epoch` u64, `maximumFee` u64, `bps` u16)
- `90..107`: `newerTransferFee` (same layout)
-/
def decodeTransferFeeConfigPayload (bytes : ByteArray) : Option TransferFeeConfig := do
  if bytes.size != transferFeeConfigSize then
    none
  let transferFeeConfigAuthority ← readBytes bytes 0 32
  let withdrawWithheldAuthority ← readBytes bytes 32 32
  let withheldAmount ← readU64LE bytes 64
  let olderTransferFee ← readTransferFee bytes 72
  let newerTransferFee ← readTransferFee bytes 90
  pure { transferFeeConfigAuthority, withdrawWithheldAuthority, withheldAmount,
         olderTransferFee, newerTransferFee }

/-- `TransferFee::calculate_fee`: `min(ceil(amount * bps / 10000), maximum_fee)`, 0 if bps or amount is 0. -/
def computeTransferFee (amount : Nat) (fee : TransferFee) : Nat :=
  if fee.transferFeeBps.toNat = 0 ∨ amount = 0 then
    0
  else
    min ((amount * fee.transferFeeBps.toNat + (maxFeeBasisPoints - 1)) / maxFeeBasisPoints)
      fee.maximumFee.toNat

/-- Amount credited to the destination token account after the fee is withheld. -/
def netReceived (amount : Nat) (fee : TransferFee) : Nat :=
  amount - computeTransferFee amount fee

/-- `TransferFeeConfig::get_epoch_fee`: the newer fee applies once `epoch ≥ newer.epoch`. -/
def effectiveFee (cfg : TransferFeeConfig) (epoch : UInt64) : TransferFee :=
  if cfg.newerTransferFee.epoch.toNat ≤ epoch.toNat then cfg.newerTransferFee
  else cfg.olderTransferFee

/-- A fee entry charges something on some transfer iff both bps and the cap are positive. -/
def chargesFee (fee : TransferFee) : Bool :=
  decide (0 < fee.transferFeeBps.toNat) && decide (0 < fee.maximumFee.toNat)

/-- Fee-free at `epoch` (zero bps or zero cap), with a charging fee scheduled for `newer.epoch`. -/
def hasScheduledFeeIncrease (cfg : TransferFeeConfig) (epoch : UInt64) : Bool :=
  decide (epoch.toNat < cfg.newerTransferFee.epoch.toNat)
    && !chargesFee cfg.olderTransferFee
    && chargesFee cfg.newerTransferFee

/-- No fee now or scheduled, and nobody can change that. -/
def isTransferFeeSafe (cfg : TransferFeeConfig) : Bool :=
  isZeroPubkey cfg.transferFeeConfigAuthority
    && cfg.olderTransferFee.transferFeeBps.toNat == 0
    && cfg.newerTransferFee.transferFeeBps.toNat == 0

/-- `current_epoch.saturating_add(2)`. -/
def satAddTwo (e : UInt64) : UInt64 :=
  UInt64.ofNat (min (e.toNat + 2) (2 ^ 64 - 1))

/--
`SetTransferFee` signed by the fee authority. Rejected (state unchanged) when the
authority is absent or `newBps > 10000`.
-/
def applySetTransferFee (cfg : TransferFeeConfig) (currentEpoch : UInt64)
    (newBps : UInt16) (newMaximumFee : UInt64) : TransferFeeConfig :=
  if isZeroPubkey cfg.transferFeeConfigAuthority || decide (maxFeeBasisPoints < newBps.toNat) then
    cfg
  else
    let older :=
      if cfg.newerTransferFee.epoch.toNat ≤ currentEpoch.toNat then cfg.newerTransferFee
      else cfg.olderTransferFee
    { cfg with
      olderTransferFee := older
      newerTransferFee :=
        { epoch := satAddTwo currentEpoch, maximumFee := newMaximumFee, transferFeeBps := newBps } }

/--
Theorem: A decoded `TransferFeeConfig` payload is exactly 108 bytes and both
authorities are 32-byte buffers.
-/
theorem transfer_fee_config_payload_size (bytes : ByteArray) (cfg : TransferFeeConfig)
    (h : decodeTransferFeeConfigPayload bytes = some cfg) :
    bytes.size = transferFeeConfigSize ∧
    cfg.transferFeeConfigAuthority.size = 32 ∧
    cfg.withdrawWithheldAuthority.size = 32 := by
  unfold decodeTransferFeeConfigPayload at h
  split at h
  · contradiction
  · rename_i hsize
    simp only [Bind.bind, Option.bind, Pure.pure] at h
    cases h0 : readBytes bytes 0 32 with
    | none => rw [h0] at h; contradiction
    | some a =>
      rw [h0] at h
      cases h1 : readBytes bytes 32 32 with
      | none => rw [h1] at h; contradiction
      | some w =>
        rw [h1] at h
        cases h2 : readU64LE bytes 64 with
        | none => rw [h2] at h; contradiction
        | some withheld =>
          rw [h2] at h
          cases h3 : readTransferFee bytes 72 with
          | none => rw [h3] at h; contradiction
          | some older =>
            rw [h3] at h
            cases h4 : readTransferFee bytes 90 with
            | none => rw [h4] at h; contradiction
            | some newer =>
              rw [h4] at h
              injection h with hEq
              subst hEq
              refine ⟨?_, readBytes_size h0, readBytes_size h1⟩
              simpa using hsize

/--
Theorem: With bps at most 10,000 the fee never exceeds `maximum_fee` and never
exceeds the transferred amount.
-/
theorem transfer_fee_bounded (amount : Nat) (fee : TransferFee)
    (hbps : fee.transferFeeBps.toNat ≤ maxFeeBasisPoints) :
    computeTransferFee amount fee ≤ fee.maximumFee.toNat ∧
    computeTransferFee amount fee ≤ amount := by
  unfold computeTransferFee
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · refine ⟨Nat.min_le_right _ _, Nat.le_trans (Nat.min_le_left _ _) ?_⟩
    have hmul : amount * fee.transferFeeBps.toNat ≤ amount * maxFeeBasisPoints :=
      Nat.mul_le_mul_left amount hbps
    unfold maxFeeBasisPoints at hmul ⊢
    omega

/--
Theorem (credit what you received): the recipient is credited exactly
`amount - fee`, so `received + fee = amount`, and whenever the fee is positive the
received amount is strictly less than the amount sent. A program that credits the
sent `amount` for a Token-2022 deposit over-credits by exactly the fee.
-/
theorem transfer_net_plus_fee_exact (amount : Nat) (fee : TransferFee)
    (hbps : fee.transferFeeBps.toNat ≤ maxFeeBasisPoints) :
    netReceived amount fee + computeTransferFee amount fee = amount ∧
    (0 < computeTransferFee amount fee → netReceived amount fee < amount) := by
  have hle := (transfer_fee_bounded amount fee hbps).2
  unfold netReceived
  omega

/--
Theorem: When a fee increase is scheduled, every transfer at the current epoch pays
0, and every positive transfer at or after `newer.epoch` pays a positive fee.
-/
theorem scheduled_fee_detected (cfg : TransferFeeConfig) (epoch : UInt64)
    (h : hasScheduledFeeIncrease cfg epoch = true) :
    (∀ amount, computeTransferFee amount (effectiveFee cfg epoch) = 0) ∧
    (∀ later : UInt64, ∀ amount, cfg.newerTransferFee.epoch.toNat ≤ later.toNat → 0 < amount →
      0 < computeTransferFee amount (effectiveFee cfg later)) := by
  unfold hasScheduledFeeIncrease chargesFee at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, Nat.not_lt] at h
  obtain ⟨⟨hlt, holder⟩, hnewer, hmax⟩ := h
  refine ⟨?_, ?_⟩
  · intro amount
    have hsel : effectiveFee cfg epoch = cfg.olderTransferFee := by
      unfold effectiveFee
      simp [Nat.not_le.mpr hlt]
    rw [hsel]
    unfold computeTransferFee
    split
    · rfl
    · rcases holder with hb | hm
      · omega
      · simp [Nat.le_zero.mp hm]
  · intro later amount hlater hamt
    have hsel : effectiveFee cfg later = cfg.newerTransferFee := by
      unfold effectiveFee
      simp [hlater]
    rw [hsel]
    unfold computeTransferFee
    have hpos : 0 < amount * cfg.newerTransferFee.transferFeeBps.toNat := Nat.mul_pos hamt hnewer
    have hne : ¬ (cfg.newerTransferFee.transferFeeBps.toNat = 0 ∨ amount = 0) := by omega
    simp only [hne, ↓reduceIte]
    unfold maxFeeBasisPoints
    apply Nat.lt_min.mpr
    constructor <;> omega

/-- Theorem: With the fee authority revoked, `SetTransferFee` leaves the config unchanged. -/
theorem fee_authority_revoked_immutable (cfg : TransferFeeConfig) (currentEpoch : UInt64)
    (newBps : UInt16) (newMaximumFee : UInt64)
    (h : isZeroPubkey cfg.transferFeeConfigAuthority = true) :
    applySetTransferFee cfg currentEpoch newBps newMaximumFee = cfg := by
  unfold applySetTransferFee
  simp [h]

/--
Theorem: An accepted `SetTransferFee` at `currentEpoch` cannot change the fee charged
in `currentEpoch` or `currentEpoch + 1`: during that window the fee in force at
`currentEpoch` keeps applying.
-/
theorem set_transfer_fee_delayed_two_epochs (cfg : TransferFeeConfig) (currentEpoch : UInt64)
    (newBps : UInt16) (newMaximumFee : UInt64) (e : UInt64)
    (hAuth : isZeroPubkey cfg.transferFeeConfigAuthority = false)
    (hBps : newBps.toNat ≤ maxFeeBasisPoints)
    (hNoOverflow : currentEpoch.toNat + 2 < 2 ^ 64)
    (hUntil : e.toNat < currentEpoch.toNat + 2) :
    effectiveFee (applySetTransferFee cfg currentEpoch newBps newMaximumFee) e =
      effectiveFee cfg currentEpoch := by
  have hsat : (satAddTwo currentEpoch).toNat = currentEpoch.toNat + 2 := by
    unfold satAddTwo
    rw [Nat.min_eq_left (by omega)]
    exact UInt64.toNat_ofNat_of_lt hNoOverflow
  have hAccept : (isZeroPubkey cfg.transferFeeConfigAuthority
      || decide (maxFeeBasisPoints < newBps.toNat)) = false := by
    simp [hAuth, Nat.not_lt.mpr hBps]
  unfold applySetTransferFee
  simp only [hAccept, Bool.false_eq_true, ↓reduceIte]
  unfold effectiveFee
  simp only [hsat, Nat.not_le.mpr hUntil, ite_false]

/--
Theorem: A transfer-fee config that is fee-free in both slots with a revoked authority
charges 0 on every transfer at every epoch and cannot be changed.
-/
theorem transfer_fee_safe_sound (cfg : TransferFeeConfig) (h : isTransferFeeSafe cfg = true)
    (currentEpoch : UInt64) (newBps : UInt16) (newMaximumFee : UInt64) :
    applySetTransferFee cfg currentEpoch newBps newMaximumFee = cfg ∧
    ∀ epoch amount, computeTransferFee amount (effectiveFee cfg epoch) = 0 := by
  unfold isTransferFeeSafe at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hauth, holder⟩, hnewer⟩ := h
  refine ⟨fee_authority_revoked_immutable cfg currentEpoch newBps newMaximumFee hauth, ?_⟩
  intro epoch amount
  unfold effectiveFee computeTransferFee
  split <;> simp [holder, hnewer]

end MintProof
