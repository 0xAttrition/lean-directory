import MintProof.Layout

namespace MintProof

/-- Whether the mint authority COption is set to `None` (0). -/
def isMintAuthorityRevoked (m : MintAccount) : Bool :=
  m.mintAuthorityOption == 0

/-- Whether the freeze authority COption is set to `None` (0). -/
def isFreezeAuthorityRevoked (m : MintAccount) : Bool :=
  m.freezeAuthorityOption == 0

/-- A mint can issue new supply only if initialized and mint authority is present. -/
def canMintTokens (m : MintAccount) : Prop :=
  m.isInitialized = true ∧ m.mintAuthorityOption ≠ 0

/-- A mint can freeze holder accounts only if initialized and freeze authority is present. -/
def canFreezeAccount (m : MintAccount) : Prop :=
  m.isInitialized = true ∧ m.freezeAuthorityOption ≠ 0

/--
Abstract SPL Token `MintTo` state transition.
When mint authority is revoked (`0`) or the mint is uninitialized, `MintTo` is rejected
and leaves the account state unchanged.
-/
def applyMintTo (m : MintAccount) (amount : UInt64) : MintAccount :=
  if m.isInitialized && m.mintAuthorityOption != 0 then
    { m with supply := m.supply + amount }
  else
    m

/-- Combined SPL Mint safety predicate: initialized, mint revoked, freeze revoked. -/
def isMintSafe (m : MintAccount) : Bool :=
  m.isInitialized && isMintAuthorityRevoked m && isFreezeAuthorityRevoked m

/-- Whether shareholder basis points sum to exactly 10,000 (100%). -/
def hasValidFeeShares (cfg : FeeSharingConfig) : Bool :=
  totalBps cfg.shareholders == bpsDenominator

/--
Abstract pump.fun `FeeSharingConfig` admin update transition.
When `adminRevoked = true`, admin updates are rejected and leave `cfg` unchanged.
-/
def applyAdminUpdate (cfg : FeeSharingConfig) (newAdmin : ByteArray)
    (newShares : List Shareholder) : FeeSharingConfig :=
  if cfg.adminRevoked then
    cfg
  else
    { cfg with admin := newAdmin, shareholders := newShares }

/-- Combined `FeeSharingConfig` safety predicate: active, admin revoked, bps sum = 10,000. -/
def isFeeConfigSafe (cfg : FeeSharingConfig) : Bool :=
  cfg.active && cfg.adminRevoked && hasValidFeeShares cfg

/-- End-to-end launch safety across both the SPL Mint and pump.fun `FeeSharingConfig`. -/
def isLaunchSafe (m : MintAccount) (cfg : FeeSharingConfig) : Bool :=
  isMintSafe m && isFeeConfigSafe cfg

/-- Theorem 1: `isMintAuthorityRevoked` holds iff `mintAuthorityOption = 0`. -/
theorem mint_authority_revoked_iff (m : MintAccount) :
    isMintAuthorityRevoked m = true ↔ m.mintAuthorityOption = 0 := by
  unfold isMintAuthorityRevoked
  exact beq_iff_eq

/-- Theorem 2: `isFreezeAuthorityRevoked` holds iff `freezeAuthorityOption = 0`. -/
theorem freeze_authority_revoked_iff (m : MintAccount) :
    isFreezeAuthorityRevoked m = true ↔ m.freezeAuthorityOption = 0 := by
  unfold isFreezeAuthorityRevoked
  exact beq_iff_eq

/-- Theorem 3: A revoked mint authority rules out minting new tokens. -/
theorem mint_authority_revoked (m : MintAccount) (h : isMintAuthorityRevoked m = true) :
    ¬ canMintTokens m := by
  intro ⟨_, hne⟩
  have hzero : m.mintAuthorityOption = 0 := (mint_authority_revoked_iff m).mp h
  exact hne hzero

/-- Theorem 4: A revoked freeze authority rules out freezing holder token accounts. -/
theorem freeze_authority_revoked (m : MintAccount) (h : isFreezeAuthorityRevoked m = true) :
    ¬ canFreezeAccount m := by
  intro ⟨_, hne⟩
  have hzero : m.freezeAuthorityOption = 0 := (freeze_authority_revoked_iff m).mp h
  exact hne hzero

/--
Theorem 5: Every successfully decoded SPL Mint comes from at least 82 bytes,
has 32-byte authority buffers, and sets `isInitialized` iff byte 45 is non-zero.
-/
theorem mint_initialized_valid (bytes : ByteArray) (m : MintAccount)
    (h : decodeMintAccount bytes = some m) :
    bytes.size ≥ splMintMinSize ∧
    m.mintAuthority.size = 32 ∧
    m.freezeAuthority.size = 32 ∧
    (m.isInitialized = true ↔ m.isInitializedRaw ≠ 0) := by
  unfold decodeMintAccount at h
  split at h
  · contradiction
  · rename_i hge
    simp only [Bind.bind, Option.bind, Pure.pure] at h
    cases h0 : readU32LE bytes 0 with
    | none => rw [h0] at h; contradiction
    | some mintOpt =>
      rw [h0] at h
      cases h1 : readBytes bytes 4 32 with
      | none => rw [h1] at h; contradiction
      | some mintAuth =>
        rw [h1] at h
        cases h2 : readU64LE bytes 36 with
        | none => rw [h2] at h; contradiction
        | some sup =>
          rw [h2] at h
          cases h3 : readU8 bytes 44 with
          | none => rw [h3] at h; contradiction
          | some dec =>
            rw [h3] at h
            cases h4 : readU8 bytes 45 with
            | none => rw [h4] at h; contradiction
            | some initRaw =>
              rw [h4] at h
              cases h5 : readU32LE bytes 46 with
              | none => rw [h5] at h; contradiction
              | some freezeOpt =>
                rw [h5] at h
                cases h6 : readBytes bytes 50 32 with
                | none => rw [h6] at h; contradiction
                | some freezeAuth =>
                  rw [h6] at h
                  injection h with hEq
                  subst hEq
                  refine ⟨by omega, readBytes_size h1, readBytes_size h6, ?_⟩
                  simp

/-- Theorem 6: A safe mint has fixed supply under any `MintTo` attempt. -/
theorem safe_mint_implies_fixed_supply (m : MintAccount) (amount : UInt64)
    (h : isMintSafe m = true) :
    (applyMintTo m amount).supply = m.supply := by
  unfold isMintSafe at h
  simp only [Bool.and_eq_true] at h
  have hzero : m.mintAuthorityOption = 0 := (mint_authority_revoked_iff m).mp h.1.2
  unfold applyMintTo
  simp [hzero]

/-- Theorem 7: `hasValidFeeShares` guarantees shareholder bps sum to 10,000. -/
theorem fee_shares_valid_sum (cfg : FeeSharingConfig) (h : hasValidFeeShares cfg = true) :
    totalBps cfg.shareholders = bpsDenominator := by
  unfold hasValidFeeShares at h
  exact beq_iff_eq.mp h

/-- Helper lemma: every shareholder's bps is bounded by `totalBps` of the list. -/
theorem shareholder_bps_le_total (shares : List Shareholder) (s : Shareholder)
    (hmem : s ∈ shares) : s.bps.toNat ≤ totalBps shares := by
  induction shares with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [totalBps]
    cases hmem with
    | head => omega
    | tail _ htl =>
      have h := ih htl
      omega

/-- Theorem 8: When shareholder bps sum to 10,000, every individual shareholder's bps is ≤ 10,000. -/
theorem fee_shares_sum_valid_bounded (shares : List Shareholder) (s : Shareholder)
    (hsum : totalBps shares = bpsDenominator) (hmem : s ∈ shares) :
    s.bps.toNat ≤ bpsDenominator := by
  have hle := shareholder_bps_le_total shares s hmem
  omega

/-- Theorem 9: When `adminRevoked` is true, admin updates are a strict no-op. -/
theorem fee_admin_locked (cfg : FeeSharingConfig) (h : cfg.adminRevoked = true)
    (newAdmin : ByteArray) (newShares : List Shareholder) :
    applyAdminUpdate cfg newAdmin newShares = cfg := by
  unfold applyAdminUpdate
  simp [h]

/--
Theorem 10: A safe `FeeSharingConfig` locks both the admin pubkey and shareholder split
against any update, preserving the 10,000 bps invariant.
-/
theorem fee_admin_locked_immutable (cfg : FeeSharingConfig) (h : isFeeConfigSafe cfg = true)
    (newAdmin : ByteArray) (newShares : List Shareholder) :
    (applyAdminUpdate cfg newAdmin newShares).admin = cfg.admin ∧
    (applyAdminUpdate cfg newAdmin newShares).shareholders = cfg.shareholders ∧
    totalBps (applyAdminUpdate cfg newAdmin newShares).shareholders = bpsDenominator := by
  unfold isFeeConfigSafe at h
  simp only [Bool.and_eq_true] at h
  have hlock := fee_admin_locked cfg h.1.2 newAdmin newShares
  have hsum := fee_shares_valid_sum cfg h.2
  rw [hlock]
  exact ⟨rfl, rfl, hsum⟩

/-- Theorem 11: An empty shareholder list sums to 0 bps. -/
theorem empty_shares_sum_zero : totalBps [] = 0 := rfl

/-- Theorem 12: A valid single-shareholder config assigns all 10,000 bps to that shareholder. -/
theorem single_shareholder_full_bps (s : Shareholder)
    (h : totalBps [s] = bpsDenominator) : s.bps.toNat = bpsDenominator := by
  simp only [totalBps, Nat.add_zero] at h
  exact h

/--
Theorem 13: Soundness of `isMintSafe`: the boolean check implies initialization,
both authorities are 0, and neither minting nor freezing can occur.
-/
theorem mint_safety_sound (m : MintAccount) (h : isMintSafe m = true) :
    m.isInitialized = true ∧
    m.mintAuthorityOption = 0 ∧
    m.freezeAuthorityOption = 0 ∧
    ¬ canMintTokens m ∧
    ¬ canFreezeAccount m := by
  unfold isMintSafe at h
  simp only [Bool.and_eq_true] at h
  have hInit := h.1.1
  have hMintRev := h.1.2
  have hFreezeRev := h.2
  exact ⟨
    hInit,
    (mint_authority_revoked_iff m).mp hMintRev,
    (freeze_authority_revoked_iff m).mp hFreezeRev,
    mint_authority_revoked m hMintRev,
    freeze_authority_revoked m hFreezeRev
  ⟩

/--
Theorem 14: Combined launch safety across SPL Mint and pump.fun `FeeSharingConfig`.
Proves initialized mint, fixed supply under `MintTo`, no account freezing,
active fee config, immutable admin/shareholders, and exact 10,000 bps sum.
-/
theorem combined_launch_safety (m : MintAccount) (cfg : FeeSharingConfig)
    (amount : UInt64) (newAdmin : ByteArray) (newShares : List Shareholder)
    (h : isLaunchSafe m cfg = true) :
    m.isInitialized = true ∧
    (applyMintTo m amount).supply = m.supply ∧
    ¬ canFreezeAccount m ∧
    cfg.active = true ∧
    applyAdminUpdate cfg newAdmin newShares = cfg ∧
    totalBps cfg.shareholders = bpsDenominator := by
  unfold isLaunchSafe at h
  simp only [Bool.and_eq_true] at h
  have hMint := mint_safety_sound m h.1
  have hSupply := safe_mint_implies_fixed_supply m amount h.1
  unfold isFeeConfigSafe at h
  simp only [Bool.and_eq_true] at h
  have hLock := fee_admin_locked cfg h.2.1.2 newAdmin newShares
  have hSum := fee_shares_valid_sum cfg h.2.2
  exact ⟨hMint.1, hSupply, hMint.2.2.2.2, h.2.1.1, hLock, hSum⟩

/--
Fee-config binding check run before any fee-sharing account is used: the account is
owned by the pump.fun fees program, sits at the canonical address (the PDA derived from
`["sharing-config", mint]`, computed outside Lean), and decodes (discriminator included)
to a config for the queried mint.
-/
def feeConfigBindingValid (expectedProgram expectedAddress expectedMint : ByteArray)
    (owner address data : ByteArray) : Bool :=
  decide (owner = expectedProgram) && decide (address = expectedAddress) &&
    match decodeFeeSharingConfig data with
    | some cfg => decide (cfg.mint = expectedMint)
    | none => false

/--
Theorem 15: A fee-sharing config that passes `feeConfigBindingValid` is owned by the
expected program, lives at the expected address, and decodes to a config whose `mint`
is the queried mint. A substituted, foreign-owned or other-mint account is rejected.
-/
theorem fee_config_binding_sound (expectedProgram expectedAddress expectedMint : ByteArray)
    (owner address data : ByteArray)
    (h : feeConfigBindingValid expectedProgram expectedAddress expectedMint owner address data = true) :
    owner = expectedProgram ∧ address = expectedAddress ∧
    ∃ cfg, decodeFeeSharingConfig data = some cfg ∧ cfg.mint = expectedMint := by
  unfold feeConfigBindingValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hOwner, hAddr⟩, hDecode⟩ := h
  refine ⟨hOwner, hAddr, ?_⟩
  cases hd : decodeFeeSharingConfig data with
  | none => rw [hd] at hDecode; contradiction
  | some cfg =>
    rw [hd] at hDecode
    exact ⟨cfg, rfl, of_decide_eq_true hDecode⟩

end MintProof
