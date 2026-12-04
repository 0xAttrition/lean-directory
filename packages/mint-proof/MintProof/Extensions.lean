import MintProof.Layout
import MintProof.Safety

namespace MintProof

/-- Byte offset of the Token-2022 `AccountType` tag after the 165-byte padded base area. -/
def token2022AccountTypeOffset : Nat := 165

/-- Byte offset where Token-2022 TLV (`u16 type`, `u16 length`, `value`) entries start. -/
def token2022TlvStartOffset : Nat := 166

/-- Token-2022 `AccountType::Mint` tag value at offset 165. -/
def token2022AccountTypeMint : UInt8 := 1

/-
Token-2022 `ExtensionType` tags (`#[repr(u16)]`, positional) from
`solana-program/token-2022` `interface/src/extension/mod.rs`, checked 3 Dec 2026
(see `docs/plan/tools-wave-1/PROBES-MINT.md`). Tag 35 is not an extension type:
it is the instruction discriminant of `InitializePermanentDelegate`.
-/

/-- `ExtensionType::Uninitialized`: TLV padding / end-of-list sentinel. -/
def extUninitialized : UInt16 := 0

/-- `ExtensionType::TransferFeeConfig`. -/
def extTransferFee : UInt16 := 1

/-- `ExtensionType::MintCloseAuthority`. -/
def extMintCloseAuthority : UInt16 := 3

/-- `ExtensionType::DefaultAccountState`. -/
def extDefaultAccountState : UInt16 := 6

/-- `ExtensionType::NonTransferable`. -/
def extNonTransferable : UInt16 := 9

/-- `ExtensionType::PermanentDelegate`. -/
def extPermanentDelegate : UInt16 := 12

/-- `ExtensionType::TransferHook`. -/
def extTransferHook : UInt16 := 14

/-- `ExtensionType::Pausable`. -/
def extPausable : UInt16 := 26

/-- Highest assigned `ExtensionType` tag (`PermissionedBurn = 28`). -/
def extMaxKnownTag : UInt16 := 28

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

/-- A tag is known iff it is an assigned, non-sentinel `ExtensionType` (1 to 28). -/
def isKnownExtensionType (t : UInt16) : Bool :=
  t != extUninitialized && t ≤ extMaxKnownTag

/-- True iff some TLV entry carries a tag this model does not know. -/
def hasUnknownExtensions (exts : List TlvExtension) : Bool :=
  exts.any (fun e => !isKnownExtensionType e.extType)

/--
Extension types that give someone other than the holder power over holder balances
or transfers: transfer fee, mint close (re-creation), default frozen state,
non-transferable, permanent delegate, transfer hook, pausable.
-/
def isDangerousExtensionType (t : UInt16) : Bool :=
  t == extTransferFee
    || t == extMintCloseAuthority
    || t == extDefaultAccountState
    || t == extNonTransferable
    || t == extPermanentDelegate
    || t == extTransferHook
    || t == extPausable

/-- Whether a decoded TLV extension entry is dangerous. -/
def isDangerousExtension (e : TlvExtension) : Bool :=
  isDangerousExtensionType e.extType

/-- Filter a TLV extension list down to the flagged dangerous extensions. -/
def dangerousExtensions (exts : List TlvExtension) : List TlvExtension :=
  exts.filter isDangerousExtension

/-- True iff no extension in `exts` is classified as dangerous. -/
def hasNoDangerousExtensions (exts : List TlvExtension) : Bool :=
  exts.all (fun e => !isDangerousExtension e)

/--
Strict Token-2022 classification ("clean"): base SPL Mint is safe, no dangerous TLV
extensions are present, and every TLV tag is a known extension type.
-/
def isStrictToken2022Safe (m : MintAccount) (exts : List TlvExtension) : Bool :=
  isMintSafe m && hasNoDangerousExtensions exts && !hasUnknownExtensions exts

/--
Theorem: `hasNoDangerousExtensions` holds iff every extension in the list
is classified as non-dangerous.
-/
theorem no_dangerous_extensions_iff (exts : List TlvExtension) :
    hasNoDangerousExtensions exts = true ↔ ∀ e ∈ exts, isDangerousExtension e = false := by
  unfold hasNoDangerousExtensions
  simp [List.all_eq_true]

private theorem dangerous_member_unsafe (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (hd : isDangerousExtension e = true) :
    hasNoDangerousExtensions exts = false := by
  cases h : hasNoDangerousExtensions exts with
  | false => rfl
  | true =>
    have hSafe := (no_dangerous_extensions_iff exts).mp h e hmem
    rw [hd] at hSafe
    contradiction

/-- Theorem: Any extension list containing Permanent Delegate (TLV type 12) fails `hasNoDangerousExtensions`. -/
theorem permanent_delegate_unsafe (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (htype : e.extType = extPermanentDelegate) :
    hasNoDangerousExtensions exts = false :=
  dangerous_member_unsafe exts e hmem (by
    unfold isDangerousExtension isDangerousExtensionType
    rw [htype]
    decide)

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
  exact ⟨hDanger, List.mem_filter.mpr ⟨hmem, hDanger⟩,
    dangerous_member_unsafe exts e hmem hDanger⟩

/-- Theorem: A Transfer Fee extension (type 1) is flagged and fails `hasNoDangerousExtensions`. -/
theorem transfer_fee_unsafe (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (htype : e.extType = extTransferFee) :
    hasNoDangerousExtensions exts = false :=
  dangerous_member_unsafe exts e hmem (by
    unfold isDangerousExtension isDangerousExtensionType
    rw [htype]
    decide)

/-- Theorem: A Default Account State extension (type 6) is flagged and fails `hasNoDangerousExtensions`. -/
theorem default_account_state_unsafe (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (htype : e.extType = extDefaultAccountState) :
    hasNoDangerousExtensions exts = false :=
  dangerous_member_unsafe exts e hmem (by
    unfold isDangerousExtension isDangerousExtensionType
    rw [htype]
    decide)

/--
Theorem: A TLV entry whose tag is not a known `ExtensionType` (for example 35, the
`InitializePermanentDelegate` instruction tag, or any tag above 28) sets
`hasUnknownExtensions` and rules out the strict "clean" classification.
-/
theorem unknown_extension_blocks_clean_classification (m : MintAccount)
    (exts : List TlvExtension) (e : TlvExtension)
    (hmem : e ∈ exts) (hunknown : isKnownExtensionType e.extType = false) :
    hasUnknownExtensions exts = true ∧ isStrictToken2022Safe m exts = false := by
  have hAny : hasUnknownExtensions exts = true := by
    unfold hasUnknownExtensions
    exact List.any_eq_true.mpr ⟨e, hmem, by simp [hunknown]⟩
  refine ⟨hAny, ?_⟩
  unfold isStrictToken2022Safe
  simp [hAny]

private theorem not_dangerous_tags (t : UInt16) (h : isDangerousExtensionType t = false) :
    t ≠ extPermanentDelegate ∧ t ≠ extTransferFee ∧ t ≠ extDefaultAccountState ∧
    t ≠ extTransferHook ∧ t ≠ extMintCloseAuthority ∧ t ≠ extNonTransferable ∧
    t ≠ extPausable := by
  unfold isDangerousExtensionType at h
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  exact ⟨h.1.1.2, h.1.1.1.1.1.1, h.1.1.1.1.2, h.1.2, h.1.1.1.1.1.2, h.1.1.1.2, h.2⟩

/--
Theorem: Soundness of `isStrictToken2022Safe`: guarantees initialized mint,
revoked mint and freeze authorities, fixed supply under `MintTo`, no account freezing,
only known extension tags, and absence of Permanent Delegate, Transfer Fee, Default
Account State, Transfer Hook, Mint Close Authority, Non-Transferable and Pausable.
-/
theorem strict_token2022_safety_sound (m : MintAccount) (exts : List TlvExtension)
    (amount : UInt64) (h : isStrictToken2022Safe m exts = true) :
    m.isInitialized = true ∧
    m.mintAuthorityOption = 0 ∧
    m.freezeAuthorityOption = 0 ∧
    (applyMintTo m amount).supply = m.supply ∧
    ¬ canMintTokens m ∧
    ¬ canFreezeAccount m ∧
    (∀ e ∈ exts, isKnownExtensionType e.extType = true) ∧
    (∀ e ∈ exts,
      e.extType ≠ extPermanentDelegate ∧
      e.extType ≠ extTransferFee ∧
      e.extType ≠ extDefaultAccountState ∧
      e.extType ≠ extTransferHook ∧
      e.extType ≠ extMintCloseAuthority ∧
      e.extType ≠ extNonTransferable ∧
      e.extType ≠ extPausable) := by
  unfold isStrictToken2022Safe at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hMint := mint_safety_sound m h.1.1
  have hSupply := safe_mint_implies_fixed_supply m amount h.1.1
  have hExts := (no_dangerous_extensions_iff exts).mp h.1.2
  have hKnown : ∀ e ∈ exts, isKnownExtensionType e.extType = true := by
    intro e hmem
    cases hk : isKnownExtensionType e.extType with
    | true => rfl
    | false =>
      have := (unknown_extension_blocks_clean_classification m exts e hmem hk).1
      rw [h.2] at this
      contradiction
  refine ⟨hMint.1, hMint.2.1, hMint.2.2.1, hSupply, hMint.2.2.2.1, hMint.2.2.2.2, hKnown, ?_⟩
  intro e hmem
  exact not_dangerous_tags e.extType (hExts e hmem)

end MintProof
