import BorshLean.Primitives
import BorshLean.Solana

/-!
  BorshLean.Solana.ProgramData

  The 45-byte header of an upgradeable-loader (loader v3) ProgramData account, the bincode
  encoding of `UpgradeableLoaderState::ProgramData { slot, upgrade_authority_address }`:
  a `u32` tag equal to 3, a `u64` last-deploy slot, then `Option<Pubkey>` as a one-byte tag
  (0 or 1) and 32 bytes. The ELF follows at byte 45
  (`UpgradeableLoaderState::size_of_programdata_metadata`).

  When the authority is removed the loader writes only the 13 bytes up to the option tag, so
  the 32 bytes after a `0` tag can hold the old key. `decode` ignores them, and `encode`
  writes zeros there.
-/

namespace BorshLean.Solana.ProgramData

open BorshLean.Primitives
open BorshLean.Solana

/-- Bytes before the ELF in a ProgramData account. -/
def headerLen : Nat := 45

/-- The decoded header: last deploy slot and upgrade authority (`none` means frozen). -/
structure Header where
  slot : UInt64
  authority : Option Pubkey
  deriving DecidableEq, Repr

/-- The 33-byte `Option<Pubkey>` field: tag 0 and zeros, or tag 1 and the key. -/
def encodeAuthority : Option Pubkey → List UInt8
  | Option.none => 0 :: List.replicate 32 0
  | Option.some pk => 1 :: pk.bytes

/-- Encode a header into its 45-byte layout. -/
def encode (h : Header) : List UInt8 :=
  encodeU32 3 ++ encodeU64 h.slot ++ encodeAuthority h.authority

/-- Decode the 45-byte header. Rejects inputs shorter than 45 bytes, a `u32` tag other than 3
    and an option tag other than 0 or 1. Returns the bytes after the header. -/
def decode (bs : List UInt8) : Option (Header × List UInt8) :=
  if bs.length < 45 then Option.none else
  match decodeU32 bs with
  | Option.none => Option.none
  | Option.some (tag, r1) =>
    if tag ≠ 3 then Option.none else
    match decodeU64 r1 with
    | Option.none => Option.none
    | Option.some (slot, r2) =>
      match r2 with
      | 0 :: r3 => Option.some (⟨slot, Option.none⟩, r3.drop 32)
      | 1 :: r3 =>
        if hk : (r3.take 32).length = 32 then
          Option.some (⟨slot, Option.some ⟨r3.take 32, hk⟩⟩, r3.drop 32)
        else Option.none
      | _ => Option.none

/-! ### Theorems -/

theorem encode_len (h : Header) : (encode h).length = 45 := by
  cases h with
  | mk slot authority =>
    cases authority with
    | none => simp [encode, encodeAuthority, u32_len, u64_len]
    | some pk => simp [encode, encodeAuthority, u32_len, u64_len, pk.len_eq]

theorem roundtrip (h : Header) (rest : List UInt8) :
    decode (encode h ++ rest) = Option.some (h, rest) := by
  have hlen : ¬ ((encode h ++ rest).length < 45) := by
    simp [List.length_append, encode_len]
  unfold decode
  simp only [hlen, ↓reduceIte]
  cases h with
  | mk slot authority =>
    simp only [encode, List.append_assoc, u32_roundtrip, u64_roundtrip]
    cases authority with
    | none =>
      simp only [encodeAuthority, List.cons_append]
      have hdrop : (List.replicate 32 (0 : UInt8) ++ rest).drop 32 = rest :=
        List.drop_left' (List.length_replicate ..)
      simp only [hdrop]
      have h3 : ¬ ((3 : UInt32) ≠ 3) := by decide
      simp only [h3, ↓reduceIte]
    | some pk =>
      simp only [encodeAuthority, List.cons_append]
      have hpk : pk.bytes.length = 32 := pk.len_eq
      have htake : (pk.bytes ++ rest).take 32 = pk.bytes := by
        rw [List.take_append_of_le_length (by omega), ← hpk, List.take_length]
      have hdrop : (pk.bytes ++ rest).drop 32 = rest := by
        rw [← hpk, List.drop_left]
      have hk : ((pk.bytes ++ rest).take 32).length = 32 := by rw [htake, hpk]
      simp only [hdrop]
      have h3 : ¬ ((3 : UInt32) ≠ 3) := by decide
      simp only [h3, ↓reduceIte, hk, ↓reduceDIte]
      cases pk with
      | mk bytes len_eq => simp only [htake]

theorem rejects_short (bs : List UInt8) (h : bs.length < 45) : decode bs = Option.none := by
  simp [decode, h]

theorem rejects_bad_tag (tag : UInt32) (tail : List UInt8) (h : tag ≠ 3) :
    decode (encodeU32 tag ++ tail) = Option.none := by
  unfold decode
  split
  · rfl
  · simp only [u32_roundtrip, h, ↓reduceIte, ne_eq, not_false_eq_true]

theorem rejects_bad_option (slot : UInt64) (t : UInt8) (tail : List UInt8) (h : t > 1) :
    decode (encodeU32 3 ++ encodeU64 slot ++ t :: tail) = Option.none := by
  unfold decode
  split
  · rfl
  · have h0 : t ≠ 0 := by intro e; subst e; contradiction
    have h1 : t ≠ 1 := by intro e; subst e; contradiction
    have h3 : ¬ ((3 : UInt32) ≠ 3) := by decide
    simp only [List.append_assoc, u32_roundtrip, h3, ↓reduceIte, u64_roundtrip]
    split
    · next heq => injection heq with e; exact absurd e h0
    · next heq => injection heq with e; exact absurd e h1
    · rfl

/-- After a `0` option tag the 32 key bytes are ignored: any stale key decodes as a removed
    authority, and the bytes after the header come back untouched. -/
theorem decode_frozen_ignores_key (slot : UInt64) (key rest : List UInt8) (hk : key.length = 32) :
    decode (encodeU32 3 ++ encodeU64 slot ++ 0 :: key ++ rest) =
      Option.some (⟨slot, Option.none⟩, rest) := by
  have hlen : ¬ ((encodeU32 3 ++ encodeU64 slot ++ 0 :: key ++ rest).length < 45) := by
    simp only [List.length_append, List.length_cons, u32_len, u64_len, hk]; omega
  unfold decode
  have h3 : ¬ ((3 : UInt32) ≠ 3) := by decide
  simp only [List.append_assoc, List.cons_append, u32_roundtrip, h3, u64_roundtrip,
    List.drop_left' hk, ↓reduceIte]
  simp only [List.append_assoc, List.cons_append] at hlen
  simp only [hlen, ↓reduceIte]

/-- `decode` reads only the first 45 bytes: on any input of at least 45 bytes it gives the
    header that the first 45 bytes decode to, and returns every later byte as the rest. -/
theorem decode_eq_take (bs : List UInt8) (h : 45 ≤ bs.length) :
    decode bs = (decode (bs.take 45)).map (fun p => (p.1, bs.drop 45)) := by
  match bs, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: t, h =>
    simp only [List.length_cons] at h
    have ht : 32 ≤ t.length := by omega
    have hl : ¬ (t.length + 13 < 45) := by omega
    have hl' : ¬ ((List.take 32 t).length + 13 < 45) := by simp; omega
    simp only [decode, decodeU32, decodeU64, List.take, List.drop, List.length_cons, hl, hl',
      ↓reduceIte]
    split
    · rfl
    · by_cases hz : a12 = 0
      · subst hz; simp_all
      · by_cases ho : a12 = 1
        · subst ho; simp_all [List.take_take]
        · split <;> (try split) <;> simp_all

/-- Whenever `decode` succeeds, the rest it returns is exactly the input after byte 45. -/
theorem decode_rest_eq_drop (bs : List UInt8) (h : Header) (r : List UInt8)
    (hd : decode bs = Option.some (h, r)) : r = bs.drop 45 := by
  by_cases hl : 45 ≤ bs.length
  · rw [decode_eq_take bs hl] at hd
    cases e : decode (bs.take 45) with
    | none => simp [e] at hd
    | some p => simp [e] at hd; exact hd.2.symm
  · rw [rejects_short bs (by omega)] at hd; contradiction

/-- Two inputs that agree on their first 45 bytes decode to the same header (or are both
    rejected): the decoded header depends on nothing after byte 45. -/
theorem decode_header_only (bs bs' : List UInt8) (h : bs.take 45 = bs'.take 45) :
    (decode bs).map Prod.fst = (decode bs').map Prod.fst := by
  have hlen := congrArg List.length h
  simp only [List.length_take] at hlen
  by_cases hl : 45 ≤ bs.length
  · have hl' : 45 ≤ bs'.length := by omega
    rw [decode_eq_take bs hl, decode_eq_take bs' hl', h, Option.map_map, Option.map_map]
    rfl
  · rw [rejects_short bs (by omega), rejects_short bs' (by omega)]

end BorshLean.Solana.ProgramData
