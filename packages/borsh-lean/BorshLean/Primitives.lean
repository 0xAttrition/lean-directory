/-!
  BorshLean.Primitives

  Little-endian Borsh encoders and decoders for unsigned integers (`u8`, `u16`,
  `u32`, `u64`) and `Bool` over `List UInt8`, with exact byte-length, roundtrip,
  and malformed-input rejection proofs in pure Lean 4 core.
-/

namespace BorshLean.Primitives

/-- Encode a single `UInt8` as a 1-byte Borsh list. -/
def encodeU8 (v : UInt8) : List UInt8 :=
  [v]

/-- Decode a single `UInt8` from the head of a byte list. -/
def decodeU8 : List UInt8 → Option (UInt8 × List UInt8)
  | b0 :: rest => some (b0, rest)
  | [] => none

/-- Encode a `UInt16` in little-endian Borsh byte order (2 bytes). -/
def encodeU16 (v : UInt16) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat (n / 256) ]

/-- Decode a little-endian `UInt16` from the first 2 bytes of a byte list. -/
def decodeU16 : List UInt8 → Option (UInt16 × List UInt8)
  | b0 :: b1 :: rest =>
    some (UInt16.ofNat (b0.toNat + b1.toNat * 256), rest)
  | _ => none

/-- Encode a `UInt32` in little-endian Borsh byte order (4 bytes). -/
def encodeU32 (v : UInt32) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat (n / 16777216) ]

/-- Decode a little-endian `UInt32` from the first 4 bytes of a byte list. -/
def decodeU32 : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let n :=
      b0.toNat +
      b1.toNat * 256 +
      b2.toNat * 65536 +
      b3.toNat * 16777216
    some (UInt32.ofNat n, rest)
  | _ => none

/-- Encode a `UInt64` in little-endian Borsh byte order (8 bytes). -/
def encodeU64 (v : UInt64) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat (n / 72057594037927936) ]

/-- Decode a little-endian `UInt64` from the first 8 bytes of a byte list. -/
def decodeU64 : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    let n :=
      b0.toNat +
      b1.toNat * 256 +
      b2.toNat * 65536 +
      b3.toNat * 16777216 +
      b4.toNat * 4294967296 +
      b5.toNat * 1099511627776 +
      b6.toNat * 281474976710656 +
      b7.toNat * 72057594037927936
    some (UInt64.ofNat n, rest)
  | _ => none

/-- Encode a `Bool` as a single Borsh byte (`0` for `false`, `1` for `true`). -/
def encodeBool (b : Bool) : List UInt8 :=
  if b then [1] else [0]

/-- Decode a Borsh `Bool`, accepting only byte values `0` and `1`. -/
def decodeBool : List UInt8 → Option (Bool × List UInt8)
  | 0 :: rest => some (false, rest)
  | 1 :: rest => some (true, rest)
  | _ => none

/-! ### Byte-length theorems -/

theorem u8_len (v : UInt8) : (encodeU8 v).length = 1 := rfl

theorem u16_len (v : UInt16) : (encodeU16 v).length = 2 := rfl

theorem u32_len (v : UInt32) : (encodeU32 v).length = 4 := rfl

theorem u64_len (v : UInt64) : (encodeU64 v).length = 8 := rfl

theorem bool_len (b : Bool) : (encodeBool b).length = 1 := by
  cases b <;> rfl

/-! ### Roundtrip theorems -/

theorem u8_roundtrip (v : UInt8) (rest : List UInt8) :
    decodeU8 (encodeU8 v ++ rest) = some (v, rest) := rfl

theorem u16_roundtrip (v : UInt16) (rest : List UInt8) :
    decodeU16 (encodeU16 v ++ rest) = some (v, rest) := by
  simp only [encodeU16, decodeU16, List.cons_append, List.nil_append]
  have hlt : v.toNat < 65536 := v.toNat_lt
  have hsum :
      (UInt8.ofNat (v.toNat % 256)).toNat +
      (UInt8.ofNat (v.toNat / 256)).toNat * 256 = v.toNat := by
    simp only [UInt8.toNat_ofNat']
    omega
  rw [hsum, UInt16.ofNat_toNat]

theorem u32_roundtrip (v : UInt32) (rest : List UInt8) :
    decodeU32 (encodeU32 v ++ rest) = some (v, rest) := by
  simp only [encodeU32, decodeU32, List.cons_append, List.nil_append]
  have hlt : v.toNat < 4294967296 := v.toNat_lt
  have hsum :
      (UInt8.ofNat (v.toNat % 256)).toNat +
      (UInt8.ofNat ((v.toNat / 256) % 256)).toNat * 256 +
      (UInt8.ofNat ((v.toNat / 65536) % 256)).toNat * 65536 +
      (UInt8.ofNat (v.toNat / 16777216)).toNat * 16777216 = v.toNat := by
    simp only [UInt8.toNat_ofNat']
    omega
  rw [hsum, UInt32.ofNat_toNat]

theorem u64_roundtrip (v : UInt64) (rest : List UInt8) :
    decodeU64 (encodeU64 v ++ rest) = some (v, rest) := by
  simp only [encodeU64, decodeU64, List.cons_append, List.nil_append]
  have hlt : v.toNat < 18446744073709551616 := v.toNat_lt
  have hsum :
      (UInt8.ofNat (v.toNat % 256)).toNat +
      (UInt8.ofNat ((v.toNat / 256) % 256)).toNat * 256 +
      (UInt8.ofNat ((v.toNat / 65536) % 256)).toNat * 65536 +
      (UInt8.ofNat ((v.toNat / 16777216) % 256)).toNat * 16777216 +
      (UInt8.ofNat ((v.toNat / 4294967296) % 256)).toNat * 4294967296 +
      (UInt8.ofNat ((v.toNat / 1099511627776) % 256)).toNat * 1099511627776 +
      (UInt8.ofNat ((v.toNat / 281474976710656) % 256)).toNat * 281474976710656 +
      (UInt8.ofNat (v.toNat / 72057594037927936)).toNat * 72057594037927936 = v.toNat := by
    simp only [UInt8.toNat_ofNat']
    omega
  rw [hsum, UInt64.ofNat_toNat]

theorem bool_roundtrip (b : Bool) (rest : List UInt8) :
    decodeBool (encodeBool b ++ rest) = some (b, rest) := by
  cases b <;> rfl

/-! ### Malformed-tag and short-buffer rejection theorems -/

theorem bool_rejects_invalid_tag (b : UInt8) (rest : List UInt8)
    (h0 : b ≠ 0) (h1 : b ≠ 1) :
    decodeBool (b :: rest) = none := by
  unfold decodeBool
  split
  · rename_i heq; cases heq; exact absurd rfl h0
  · rename_i heq; cases heq; exact absurd rfl h1
  · rfl

theorem u16_rejects_short (bs : List UInt8) (h : bs.length < 2) :
    decodeU16 bs = none := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => simp at h; omega

theorem u32_rejects_short (bs : List UInt8) (h : bs.length < 4) :
    decodeU32 bs = none := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => simp at h; omega

theorem u64_rejects_short (bs : List UInt8) (h : bs.length < 8) :
    decodeU64 bs = none := by
  match bs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
  | [_, _, _, _, _, _] => rfl
  | [_, _, _, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at h; omega

end BorshLean.Primitives
