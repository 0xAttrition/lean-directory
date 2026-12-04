/-
Solana transaction wire format: compact-u16 ("short_vec") lengths, message version
dispatch, and v0 address-lookup-table account resolution.

Sources (checked 3 Dec 2026):
- compact-u16: https://github.com/anza-xyz/solana-sdk/blob/master/short-vec/src/lib.rs
  (`visit_byte`: at most 3 bytes, a zero byte after the first is an alias, the third byte
  must not continue, value must fit in u16)
- version prefix: https://github.com/anza-xyz/solana-sdk/blob/master/message/src/versions/mod.rs
  (`MESSAGE_VERSION_PREFIX = 0x80`; high bit clear means legacy)
- v0 key order: https://github.com/anza-xyz/solana-sdk/blob/master/message/src/versions/v0/mod.rs
  (static keys, then every writable lookup, then every readonly lookup)

Bytes are modelled as `Nat`; the decoder rejects any value of 256 or more.
-/
namespace AgentGuard.WireFormat

/-- Encode a length as compact-u16 (little-endian base-128, continuation bit 0x80). -/
def encodeCompactU16 (n : Nat) : List Nat :=
  if n < 128 then [n]
  else if n < 16384 then [n % 128 + 128, n / 128]
  else [n % 128 + 128, n / 128 % 128 + 128, n / 16384]

/-- Decode a compact-u16 prefix, returning `(value, bytesConsumed)`.
Rejects aliases (a zero byte after the first), a continuing third byte, and values above 65535,
exactly as Agave's `visit_byte` does. -/
def decodeCompactU16 : List Nat → Option (Nat × Nat)
  | [] => none
  | b0 :: rest =>
    if b0 < 128 then some (b0, 1)
    else if 256 ≤ b0 then none
    else match rest with
      | [] => none
      | b1 :: rest' =>
        if b1 = 0 then none
        else if b1 < 128 then some (b0 - 128 + b1 * 128, 2)
        else if 256 ≤ b1 then none
        else match rest' with
          | [] => none
          | b2 :: _ =>
            if b2 = 0 ∨ 4 ≤ b2 then none
            else some (b0 - 128 + (b1 - 128) * 128 + b2 * 16384, 3)

/-- Message versions this decoder accepts. -/
inductive MsgVersion where
  | legacy
  | v0
  deriving Repr, DecidableEq

/-- Dispatch on the first message byte. Any versioned prefix other than v0 (for example
`0x81`, version 1) is rejected. -/
def parseMsgVersion (b0 : Nat) : Option MsgVersion :=
  if b0 < 128 then some .legacy
  else if b0 = 128 then some .v0
  else none

/-- Resolve an instruction account index against static keys followed by the keys loaded
from address lookup tables (writable lookups first, then readonly lookups). -/
def resolveAccountKey (staticKeys loadedKeys : List String) (idx : Nat) : Option String :=
  (staticKeys ++ loadedKeys)[idx]?

/-- Every length up to 65535 survives encode-then-decode, whatever bytes follow it, and the
decoder reports exactly the encoded width. -/
theorem compact_u16_roundtrip (n : Nat) (h : n ≤ 65535) (rest : List Nat) :
    decodeCompactU16 (encodeCompactU16 n ++ rest) = some (n, (encodeCompactU16 n).length) := by
  unfold encodeCompactU16
  by_cases h1 : n < 128
  · simp [h1, decodeCompactU16]
  · by_cases h2 : n < 16384
    · have hb0 : ¬ (n % 128 + 128 < 128) := by omega
      have hb0' : ¬ (256 ≤ n % 128 + 128) := by omega
      have hb1 : ¬ (n / 128 = 0) := by omega
      have hb1' : n / 128 < 128 := by omega
      simp only [h1, h2, ite_false, ite_true, List.cons_append, List.nil_append, decodeCompactU16,
        hb0, hb0', hb1, hb1', List.length_cons, List.length_nil]
      congr 2
      omega
    · have hb0 : ¬ (n % 128 + 128 < 128) := by omega
      have hb0' : ¬ (256 ≤ n % 128 + 128) := by omega
      have hb1 : ¬ (n / 128 % 128 + 128 = 0) := by omega
      have hb1' : ¬ (n / 128 % 128 + 128 < 128) := by omega
      have hb1'' : ¬ (256 ≤ n / 128 % 128 + 128) := by omega
      have hb2 : ¬ (n / 16384 = 0 ∨ 4 ≤ n / 16384) := by omega
      simp only [h1, h2, ite_false, List.cons_append, List.nil_append, decodeCompactU16,
        hb0, hb0', hb1, hb1', hb1'', hb2, List.length_cons, List.length_nil]
      congr 2
      omega

/-- Canonical encoding: whenever the decoder accepts a prefix, that prefix is byte-for-byte the
unique encoding of the decoded value, and the value fits in u16. Two different byte strings
can never decode to the same length, so a signed message has one parse. -/
theorem compact_u16_canonical (bs : List Nat) (n len : Nat)
    (h : decodeCompactU16 bs = some (n, len)) :
    bs.take len = encodeCompactU16 n ∧ n ≤ 65535 := by
  match bs, h with
  | b0 :: rest, h =>
    unfold decodeCompactU16 at h
    by_cases c0 : b0 < 128
    · simp only [c0, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [encodeCompactU16, c0]
      omega
    · have c0' : ¬ (256 ≤ b0) := by
        intro hc; simp [c0, hc] at h
      simp only [c0, c0', ite_false] at h
      match rest, h with
      | b1 :: rest', h =>
        by_cases d0 : b1 = 0
        · simp [d0] at h
        by_cases d1 : b1 < 128
        · simp only [d0, d1, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have e1 : ¬ (b0 - 128 + b1 * 128 < 128) := by omega
          have e2 : b0 - 128 + b1 * 128 < 16384 := by omega
          simp only [encodeCompactU16, e1, e2, ite_false, ite_true, List.take_succ_cons,
            List.take_zero, List.cons.injEq, and_true]
          omega
        · have d2 : ¬ (256 ≤ b1) := by
            intro hc; simp [d0, d1, hc] at h
          simp only [d0, d1, d2, ite_false] at h
          match rest', h with
          | b2 :: _, h =>
            by_cases g : b2 = 0 ∨ 4 ≤ b2
            · simp [g] at h
            · simp only [g, ite_false, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have e1 : ¬ (b0 - 128 + (b1 - 128) * 128 + b2 * 16384 < 128) := by omega
              have e2 : ¬ (b0 - 128 + (b1 - 128) * 128 + b2 * 16384 < 16384) := by omega
              simp only [encodeCompactU16, e1, e2, ite_false, List.take_succ_cons,
                List.take_zero, List.cons.injEq, and_true]
              omega

/-- Version dispatch matches Agave: a first message byte with the high bit clear is a legacy
header, `0x80` is v0, and every other versioned prefix (including version 1, `0x81`) is
rejected instead of being misparsed. -/
theorem message_version_dispatch_sound (b0 : Nat) :
    (parseMsgVersion b0 = some .legacy ↔ b0 < 128) ∧
    (parseMsgVersion b0 = some .v0 ↔ b0 = 128) ∧
    (parseMsgVersion b0 = none ↔ 128 < b0) := by
  unfold parseMsgVersion
  by_cases h1 : b0 < 128
  · simp [h1]; omega
  · by_cases h2 : b0 = 128
    · simp [h2]
    · simp [h1, h2]; omega

/-- An account index resolves if and only if it is inside the static keys plus the loaded
lookup-table keys; an out-of-range index never silently picks some other account. Static keys
keep their positions, so lookups can never shadow the fee payer or a signer. -/
theorem alt_index_bounds_sound (staticKeys loadedKeys : List String) (idx : Nat) :
    (resolveAccountKey staticKeys loadedKeys idx = none ↔
      staticKeys.length + loadedKeys.length ≤ idx) ∧
    (idx < staticKeys.length → resolveAccountKey staticKeys loadedKeys idx = staticKeys[idx]?) := by
  unfold resolveAccountKey
  constructor
  · simp
  · intro h
    rw [List.getElem?_append_left h]

end AgentGuard.WireFormat
