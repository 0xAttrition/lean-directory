import MintProof.Layout
import MintProof.Safety

namespace MintProof

/-- Byte offset of the Token-2022 `AccountType` tag after the 165-byte padded base area. -/
def token2022AccountTypeOffset : Nat := 165

/-- Byte offset where Token-2022 TLV (`u16 type`, `u16 length`, `value`) entries start. -/
def token2022TlvStartOffset : Nat := 166

/-- Token-2022 `AccountType::Mint` tag value at offset 165. -/
def token2022AccountTypeMint : UInt8 := 1

/-- Token-2022 TLV padding / end-of-list sentinel (`ExtensionType::Uninitialized`). -/
def extUninitialized : UInt16 := 0

/-- Token-2022 Transfer Fee extension type (`ExtensionType::TransferFeeConfig = 1`). -/
def extTransferFee : UInt16 := 1

/-- Token-2022 Default Account State extension type (`ExtensionType::DefaultAccountState = 6`). -/
def extDefaultAccountState : UInt16 := 6

/-- Token-2022 canonical TLV tag for Permanent Delegate (`ExtensionType::PermanentDelegate = 12`). -/
def extPermanentDelegateTlv : UInt16 := 12

/-- Token-2022 Transfer Hook extension type (`ExtensionType::TransferHook = 14`). -/
def extTransferHook : UInt16 := 14

/-- Token-2022 Permanent Delegate tag (`35`). -/
def extPermanentDelegate : UInt16 := 35

/-- Decoded Token-2022 TLV extension header with exact byte offset in the account buffer. -/
structure TlvExtension where
  extType : UInt16
  length : UInt16
  offset : Nat
  deriving BEq, DecidableEq

/-- Fuel-bounded parser for Token-2022 TLV entries starting at `off`. -/
def decodeTlvList (bytes : ByteArray) (off : Nat) : Nat → Option (List TlvExtension)
  | 0 =>
    if off == bytes.size then some [] else none
  | fuel + 1 =>
    if off == bytes.size then
      some []
    else if off + 2 > bytes.size then
      none
    else
      match readU16LE bytes off with
      | none => none
      | some extType =>
        if extType == extUninitialized then
          some []
        else if off + 4 > bytes.size then
          none
        else
          match readU16LE bytes (off + 2) with
          | none => none
          | some len =>
            let nextOff := off + 4 + len.toNat
            if nextOff ≤ bytes.size then
              match decodeTlvList bytes nextOff fuel with
              | none => none
              | some rest => some ({ extType, length := len, offset := off } :: rest)
            else
              none

/--
Decode Token-2022 TLV extensions from raw mint account bytes.
Accounts of length ≤ 165 bytes have no TLV area and decode to `some []`.
Accounts longer than 165 bytes require `bytes[165] = 1` (`AccountType::Mint`)
and well-formed TLV entries starting at byte 166.
-/
def decodeToken2022Extensions (bytes : ByteArray) : Option (List TlvExtension) := do
  if bytes.size ≤ token2022AccountTypeOffset then
    some []
  else
    let acctType ← readU8 bytes token2022AccountTypeOffset
    if acctType != token2022AccountTypeMint then
      none
    else
      decodeTlvList bytes token2022TlvStartOffset (bytes.size - token2022TlvStartOffset)

/-- Whether a Token-2022 extension type tag is classified as dangerous for token holders. -/
def isDangerousExtensionType (t : UInt16) : Bool :=
  t == extTransferFee
    || t == extDefaultAccountState
    || t == extPermanentDelegateTlv
    || t == extTransferHook
    || t == extPermanentDelegate

/-- Whether a decoded TLV extension entry is dangerous. -/
def isDangerousExtension (e : TlvExtension) : Bool :=
  isDangerousExtensionType e.extType

/-- Filter a TLV extension list down to the flagged dangerous extensions. -/
def dangerousExtensions (exts : List TlvExtension) : List TlvExtension :=
  exts.filter isDangerousExtension

/-- True iff no extension in `exts` is classified as dangerous. -/
def hasNoDangerousExtensions (exts : List TlvExtension) : Bool :=
  exts.all (fun e => !isDangerousExtension e)

/-- Strict Token-2022 safety: base SPL Mint is safe AND no dangerous TLV extensions are present. -/
def isStrictToken2022Safe (m : MintAccount) (exts : List TlvExtension) : Bool :=
  isMintSafe m && hasNoDangerousExtensions exts

/--
Theorem: `hasNoDangerousExtensions` holds iff every extension in the list
is classified as non-dangerous.
-/
theorem no_dangerous_extensions_iff (exts : List TlvExtension) :
    hasNoDangerousExtensions exts = true ↔ ∀ e ∈ exts, isDangerousExtension e = false := by
  unfold hasNoDangerousExtensions
  simp [List.all_eq_true]

/--
Theorem: Any extension list containing Permanent Delegate (type 35) fails
`hasNoDangerousExtensions`.
-/
theorem permanent_delegate_unsafe (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (htype : e.extType = extPermanentDelegate) :
    hasNoDangerousExtensions exts = false := by
  cases h : hasNoDangerousExtensions exts with
  | false => rfl
  | true =>
    have hSafe := (no_dangerous_extensions_iff exts).mp h e hmem
    unfold isDangerousExtension isDangerousExtensionType at hSafe
    rw [htype] at hSafe
    simp [extPermanentDelegate, extTransferFee, extDefaultAccountState,
      extPermanentDelegateTlv, extTransferHook] at hSafe

/--
Theorem: Any extension list containing the canonical SPL Token-2022 TLV
Permanent Delegate tag (type 12) fails `hasNoDangerousExtensions`.
-/
theorem permanent_delegate_tlv_unsafe (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (htype : e.extType = extPermanentDelegateTlv) :
    hasNoDangerousExtensions exts = false := by
  cases h : hasNoDangerousExtensions exts with
  | false => rfl
  | true =>
    have hSafe := (no_dangerous_extensions_iff exts).mp h e hmem
    unfold isDangerousExtension isDangerousExtensionType at hSafe
    rw [htype] at hSafe
    simp [extPermanentDelegate, extTransferFee, extDefaultAccountState,
      extPermanentDelegateTlv, extTransferHook] at hSafe

/--
Theorem: A Transfer Hook extension (type 14) is classified as dangerous,
appears in `dangerousExtensions`, and causes `hasNoDangerousExtensions` to be `false`.
-/
theorem transfer_hook_flagged (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (htype : e.extType = extTransferHook) :
    isDangerousExtension e = true ∧
    e ∈ dangerousExtensions exts ∧
    hasNoDangerousExtensions exts = false := by
  have hDanger : isDangerousExtension e = true := by
    unfold isDangerousExtension isDangerousExtensionType
    rw [htype]
    decide
  have hInFilter : e ∈ dangerousExtensions exts := by
    unfold dangerousExtensions
    exact List.mem_filter.mpr ⟨hmem, hDanger⟩
  have hNotSafe : hasNoDangerousExtensions exts = false := by
    cases h : hasNoDangerousExtensions exts with
    | false => rfl
    | true =>
      have hSafe := (no_dangerous_extensions_iff exts).mp h e hmem
      rw [hDanger] at hSafe
      contradiction
  exact ⟨hDanger, hInFilter, hNotSafe⟩

/--
Theorem: A Transfer Fee extension (type 1) is flagged and fails `hasNoDangerousExtensions`.
-/
theorem transfer_fee_unsafe (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (htype : e.extType = extTransferFee) :
    hasNoDangerousExtensions exts = false := by
  cases h : hasNoDangerousExtensions exts with
  | false => rfl
  | true =>
    have hSafe := (no_dangerous_extensions_iff exts).mp h e hmem
    unfold isDangerousExtension isDangerousExtensionType at hSafe
    rw [htype] at hSafe
    simp [extPermanentDelegate, extTransferFee, extDefaultAccountState,
      extPermanentDelegateTlv, extTransferHook] at hSafe

/--
Theorem: A Default Account State extension (type 6) is flagged and fails `hasNoDangerousExtensions`.
-/
theorem default_account_state_unsafe (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (htype : e.extType = extDefaultAccountState) :
    hasNoDangerousExtensions exts = false := by
  cases h : hasNoDangerousExtensions exts with
  | false => rfl
  | true =>
    have hSafe := (no_dangerous_extensions_iff exts).mp h e hmem
    unfold isDangerousExtension isDangerousExtensionType at hSafe
    rw [htype] at hSafe
    simp [extPermanentDelegate, extTransferFee, extDefaultAccountState,
      extPermanentDelegateTlv, extTransferHook] at hSafe

/--
Theorem: Soundness of `isStrictToken2022Safe`: guarantees initialized mint,
revoked mint and freeze authorities, fixed supply under `MintTo`, no account freezing,
and complete absence of Permanent Delegate, Transfer Fee, Default Account State,
and Transfer Hook extensions.
-/
theorem strict_token2022_safety_sound (m : MintAccount) (exts : List TlvExtension)
    (amount : UInt64) (h : isStrictToken2022Safe m exts = true) :
    m.isInitialized = true ∧
    m.mintAuthorityOption = 0 ∧
    m.freezeAuthorityOption = 0 ∧
    (applyMintTo m amount).supply = m.supply ∧
    ¬ canMintTokens m ∧
    ¬ canFreezeAccount m ∧
    (∀ e ∈ exts, isDangerousExtension e = false) ∧
    (∀ e ∈ exts,
      e.extType ≠ extPermanentDelegate ∧
      e.extType ≠ extPermanentDelegateTlv ∧
      e.extType ≠ extTransferFee ∧
      e.extType ≠ extDefaultAccountState ∧
      e.extType ≠ extTransferHook) := by
  unfold isStrictToken2022Safe at h
  simp only [Bool.and_eq_true] at h
  have hMint := mint_safety_sound m h.1
  have hSupply := safe_mint_implies_fixed_supply m amount h.1
  have hExts := (no_dangerous_extensions_iff exts).mp h.2
  refine ⟨hMint.1, hMint.2.1, hMint.2.2.1, hSupply, hMint.2.2.2.1, hMint.2.2.2.2, hExts, ?_⟩
  intro e hmem
  have hSafe := hExts e hmem
  unfold isDangerousExtension isDangerousExtensionType at hSafe
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hSafe
  exact ⟨hSafe.2, hSafe.1.1.2, hSafe.1.1.1.1, hSafe.1.1.1.2, hSafe.1.2⟩

end MintProof
