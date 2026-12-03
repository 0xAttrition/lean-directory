import BorshLean.Primitives

/-!
  BorshLean.Solana

  Formal Solana wire-format structures and theorems built on `BorshLean.Primitives`:
  - `COptionPubkey`: 4-byte little-endian `u32` tag (`0` or `1`) + 32-byte payload
    (36 bytes total), matching SPL Token `COption<Pubkey>`.
  - `AnchorDiscriminator`: 8-byte Anchor account/instruction prefix discriminator.
  - `BorshVec`: bounded `u32` length-prefixed vector codec with exact size and
    roundtrip proofs.
-/

namespace BorshLean.Solana

open BorshLean.Primitives

/-- A 32-byte Solana public key. -/
structure Pubkey where
  bytes : List UInt8
  len_eq : bytes.length = 32
  deriving DecidableEq, Repr

/-- SPL Token `COption<Pubkey>` (4-byte LE tag + 32-byte payload = 36 bytes). -/
inductive COptionPubkey where
  | none : COptionPubkey
  | some (pk : Pubkey) : COptionPubkey
  deriving DecidableEq, Repr

/-- Encode a `COptionPubkey` into its canonical 36-byte SPL Token layout. -/
def encodeCOptionPubkey : COptionPubkey → List UInt8
  | .none => encodeU32 0 ++ List.replicate 32 0
  | .some pk => encodeU32 1 ++ pk.bytes

/-- Decode a 36-byte SPL Token `COption<Pubkey>`, rejecting tags other than `0` and `1`
    and rejecting buffers shorter than 36 bytes. -/
def decodeCOptionPubkey (bs : List UInt8) : Option (COptionPubkey × List UInt8) :=
  match decodeU32 bs with
  | Option.none => Option.none
  | Option.some (tag, afterTag) =>
    if hlen : afterTag.length ≥ 32 then
      let rest := afterTag.drop 32
      if tag = 0 then
        Option.some (.none, rest)
      else if tag = 1 then
        let payload := afterTag.take 32
        have hpay : payload.length = 32 := by
          simp [payload]
          omega
        Option.some (.some ⟨payload, hpay⟩, rest)
      else
        Option.none
    else
      Option.none

/-- An 8-byte Anchor discriminator (`sha256("<namespace>:<name>")[0..8]`). -/
structure AnchorDiscriminator where
  bytes : List UInt8
  len_eq : bytes.length = 8
  deriving DecidableEq, Repr

/-- Return `true` iff `data` has at least 8 bytes and its first 8 bytes equal `expected`. -/
def checkAnchorDiscriminator (expected : AnchorDiscriminator) (data : List UInt8) : Bool :=
  decide (data.length ≥ 8) && (data.take 8 == expected.bytes)

/-- A Borsh vector whose element count is bounded by `maxLen`. -/
structure BorshVec (α : Type) (maxLen : Nat) where
  items : List α
  bounded : items.length ≤ maxLen
  deriving DecidableEq, Repr

/-- Encode a `BorshVec` as a 4-byte LE `u32` item count followed by each item's bytes. -/
def encodeBorshVec {α : Type} {maxLen : Nat}
    (encElem : α → List UInt8) (v : BorshVec α maxLen) : List UInt8 :=
  encodeU32 (UInt32.ofNat v.items.length) ++ v.items.flatMap encElem

/-- Decode exactly `n` consecutive elements using `decElem`. -/
def decodeElems {α : Type} (decElem : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, bs => Option.some ([], bs)
  | n + 1, bs =>
    match decElem bs with
    | Option.none => Option.none
    | Option.some (x, rest1) =>
      match decodeElems decElem n rest1 with
      | Option.none => Option.none
      | Option.some (xs, rest2) => Option.some (x :: xs, rest2)

/-- Decode a bounded `BorshVec`, rejecting declared lengths exceeding `maxLen`. -/
def decodeBorshVec {α : Type} (maxLen : Nat)
    (decElem : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (BorshVec α maxLen × List UInt8) :=
  match decodeU32 bs with
  | Option.none => Option.none
  | Option.some (countU32, afterLen) =>
    let count := countU32.toNat
    if hBound : count ≤ maxLen then
      match decodeElems decElem count afterLen with
      | Option.none => Option.none
      | Option.some (xs, rest) =>
        if hLen : xs.length = count then
          Option.some (⟨xs, hLen ▸ hBound⟩, rest)
        else
          Option.none
    else
      Option.none

/-! ### COptionPubkey theorems -/

theorem coption_none_len :
    (encodeCOptionPubkey .none).length = 36 := by
  simp [encodeCOptionPubkey, u32_len]

theorem coption_some_len (pk : Pubkey) :
    (encodeCOptionPubkey (.some pk)).length = 36 := by
  simp [encodeCOptionPubkey, u32_len, pk.len_eq]

theorem coption_roundtrip (opt : COptionPubkey) (rest : List UInt8) :
    decodeCOptionPubkey (encodeCOptionPubkey opt ++ rest) = Option.some (opt, rest) := by
  cases opt with
  | none =>
    simp only [encodeCOptionPubkey, List.append_assoc, decodeCOptionPubkey, u32_roundtrip]
    simp
  | some pk =>
    simp only [encodeCOptionPubkey, List.append_assoc, decodeCOptionPubkey, u32_roundtrip]
    have hpk : pk.bytes.length = 32 := pk.len_eq
    have hlen : (pk.bytes ++ rest).length ≥ 32 := by
      simp [hpk]
    have htake : (pk.bytes ++ rest).take 32 = pk.bytes := by
      rw [List.take_append_of_le_length (by omega), ← hpk, List.take_length]
    have hdrop : (pk.bytes ++ rest).drop 32 = rest := by
      rw [← hpk, List.drop_left]
    simp only [hlen, ↓reduceDIte, hdrop]
    have hne : (1 : UInt32) ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    cases pk with
    | mk bytes len_eq =>
      simp only [htake]

theorem coption_rejects_bad_tag (tag : UInt32) (tail : List UInt8)
    (h0 : tag ≠ 0) (h1 : tag ≠ 1) :
    decodeCOptionPubkey (encodeU32 tag ++ tail) = Option.none := by
  simp only [decodeCOptionPubkey, u32_roundtrip]
  by_cases hlen : tail.length ≥ 32
  · simp only [hlen, ↓reduceDIte, h0, h1, ↓reduceIte]
  · simp only [hlen, ↓reduceDIte]

theorem coption_rejects_short (bs : List UInt8) (h : bs.length < 36) :
    decodeCOptionPubkey bs = Option.none := by
  unfold decodeCOptionPubkey
  match hdec : decodeU32 bs with
  | Option.none => rfl
  | Option.some (tag, afterTag) =>
    have h4 : bs.length = afterTag.length + 4 := by
      match bs with
      | [] => simp [decodeU32] at hdec
      | [_] => simp [decodeU32] at hdec
      | [_, _] => simp [decodeU32] at hdec
      | [_, _, _] => simp [decodeU32] at hdec
      | _ :: _ :: _ :: _ :: rest =>
        simp [decodeU32] at hdec
        rcases hdec with ⟨_, rfl⟩
        simp
    have hshort : ¬ (afterTag.length ≥ 32) := by omega
    simp [hshort]

/-! ### AnchorDiscriminator theorems -/

theorem discriminator_match_sound (expected : AnchorDiscriminator) (data : List UInt8) :
    checkAnchorDiscriminator expected data = true ↔
      data.length ≥ 8 ∧ data.take 8 = expected.bytes := by
  simp [checkAnchorDiscriminator]

theorem discriminator_match_prefix (expected : AnchorDiscriminator) (body : List UInt8) :
    checkAnchorDiscriminator expected (expected.bytes ++ body) = true := by
  rw [discriminator_match_sound]
  have hexp : expected.bytes.length = 8 := expected.len_eq
  constructor
  · simp [hexp]
  · rw [List.take_append_of_le_length (by omega), ← hexp, List.take_length]

theorem discriminator_rejects_short (expected : AnchorDiscriminator) (data : List UInt8)
    (h : data.length < 8) :
    checkAnchorDiscriminator expected data = false := by
  simp only [checkAnchorDiscriminator, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  left
  omega

/-! ### BorshVec theorems -/

private theorem flatMap_len_const {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) :
    ∀ (xs : List α), (xs.flatMap f).length = xs.length * k
  | [] => by simp
  | x :: xs => by
    simp [List.flatMap_cons, List.length_append, hf x, flatMap_len_const f k hf xs,
      Nat.succ_mul, Nat.add_comm]

theorem borsh_vec_len_exact {α : Type} {maxLen : Nat}
    (encElem : α → List UInt8) (elemSize : Nat)
    (helem : ∀ x, (encElem x).length = elemSize)
    (v : BorshVec α maxLen) :
    (encodeBorshVec encElem v).length = 4 + v.items.length * elemSize := by
  simp [encodeBorshVec, List.length_append, u32_len, flatMap_len_const encElem elemSize helem]

private theorem decodeElems_roundtrip {α : Type}
    (encElem : α → List UInt8) (decElem : List UInt8 → Option (α × List UInt8))
    (hrt : ∀ x rest, decElem (encElem x ++ rest) = Option.some (x, rest)) :
    ∀ (xs : List α) (rest : List UInt8),
      decodeElems decElem xs.length (xs.flatMap encElem ++ rest) = Option.some (xs, rest)
  | [], rest => by simp [decodeElems]
  | x :: xs, rest => by
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, decodeElems, hrt]
    rw [decodeElems_roundtrip encElem decElem hrt xs rest]

theorem borsh_vec_roundtrip {α : Type} {maxLen : Nat}
    (hmax : maxLen < 4294967296)
    (encElem : α → List UInt8) (decElem : List UInt8 → Option (α × List UInt8))
    (hrt : ∀ x rest, decElem (encElem x ++ rest) = Option.some (x, rest))
    (v : BorshVec α maxLen) (rest : List UInt8) :
    decodeBorshVec maxLen decElem (encodeBorshVec encElem v ++ rest) = Option.some (v, rest) := by
  cases v with
  | mk items bounded =>
    simp only [encodeBorshVec, List.append_assoc, decodeBorshVec, u32_roundtrip]
    have hlt : items.length < 4294967296 := by omega
    have hcount : (UInt32.ofNat items.length).toNat = items.length := by
      simp only [UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt hlt
    simp only [hcount, bounded, ↓reduceDIte]
    rw [decodeElems_roundtrip encElem decElem hrt items rest]
    simp

theorem borsh_vec_rejects_over_bound {α : Type} (maxLen : Nat)
    (decElem : List UInt8 → Option (α × List UInt8))
    (count : UInt32) (payload : List UInt8) (hover : count.toNat > maxLen) :
    decodeBorshVec maxLen decElem (encodeU32 count ++ payload) = Option.none := by
  simp only [decodeBorshVec, u32_roundtrip]
  have hnot : ¬ (count.toNat ≤ maxLen) := by omega
  simp [hnot]

end BorshLean.Solana
