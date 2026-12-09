namespace MintProof

/-- Minimum byte length of an SPL Token / Token-2022 Mint account. -/
def splMintMinSize : Nat := 82

/-- Anchor account discriminator for pump.fun `SharingConfig`. -/
def feeSharingDiscriminator : List UInt8 :=
  [216, 74, 9, 0, 56, 140, 93, 75]

/-- Header size in bytes before the variable-length shareholder vector. -/
def feeSharingHeaderSize : Nat := 80

/-- Byte size of each shareholder entry (32-byte pubkey + 2-byte u16 LE bps). -/
def shareholderEntrySize : Nat := 34

/-- Maximum number of shareholders permitted in pump.fun `SharingConfig`. -/
def maxShareholders : Nat := 10

/-- Basis points denominator (100% = 10,000 bps). -/
def bpsDenominator : Nat := 10000

/-- Read a single byte at `off`, returning `none` if out of bounds. -/
def readU8 (bytes : ByteArray) (off : Nat) : Option UInt8 :=
  if h : off < bytes.size then
    some (bytes.get off h)
  else
    none

/-- Read a little-endian `UInt16` starting at `off`. -/
def readU16LE (bytes : ByteArray) (off : Nat) : Option UInt16 := do
  let b0 ← readU8 bytes off
  let b1 ← readU8 bytes (off + 1)
  pure (b0.toUInt16 ||| (b1.toUInt16 <<< 8))

/-- Read a little-endian `UInt32` starting at `off`. -/
def readU32LE (bytes : ByteArray) (off : Nat) : Option UInt32 := do
  let b0 ← readU8 bytes off
  let b1 ← readU8 bytes (off + 1)
  let b2 ← readU8 bytes (off + 2)
  let b3 ← readU8 bytes (off + 3)
  pure (b0.toUInt32
    ||| (b1.toUInt32 <<< 8)
    ||| (b2.toUInt32 <<< 16)
    ||| (b3.toUInt32 <<< 24))

/-- Read a little-endian `UInt64` starting at `off`. -/
def readU64LE (bytes : ByteArray) (off : Nat) : Option UInt64 := do
  let lo ← readU32LE bytes off
  let hi ← readU32LE bytes (off + 4)
  pure (lo.toUInt64 ||| (hi.toUInt64 <<< 32))

/-- Read a contiguous slice of `len` bytes starting at `off`. -/
def readBytes (bytes : ByteArray) (off len : Nat) : Option ByteArray :=
  if off + len ≤ bytes.size then
    some (bytes.extract off (off + len))
  else
    none

/-- Check whether `bytes` starting at `off` matches `expected` byte-for-byte. -/
def bytesMatchAt (bytes : ByteArray) (off : Nat) : List UInt8 → Bool
  | [] => true
  | b :: rest =>
    match readU8 bytes off with
    | some actual => (actual == b) && bytesMatchAt bytes (off + 1) rest
    | none => false

/-- Decoded SPL Token / Token-2022 Mint account (82-byte base layout). -/
structure MintAccount where
  mintAuthorityOption : UInt32
  mintAuthority : ByteArray
  supply : UInt64
  decimals : UInt8
  isInitializedRaw : UInt8
  isInitialized : Bool
  freezeAuthorityOption : UInt32
  freezeAuthority : ByteArray
  deriving BEq

/--
Decode an SPL Token / Token-2022 Mint account from raw account bytes.
Exact byte offsets:
- `0..3`: `mintAuthorityOption` (u32 LE; 0 = None, 1 = Some)
- `4..35`: `mintAuthority` (32 bytes)
- `36..43`: `supply` (u64 LE)
- `44`: `decimals` (u8)
- `45`: `isInitialized` (u8; non-zero = true)
- `46..49`: `freezeAuthorityOption` (u32 LE; 0 = None, 1 = Some)
- `50..81`: `freezeAuthority` (32 bytes)
-/
def decodeMintAccount (bytes : ByteArray) : Option MintAccount := do
  if bytes.size < splMintMinSize then
    none
  let mintAuthorityOption ← readU32LE bytes 0
  let mintAuthority ← readBytes bytes 4 32
  let supply ← readU64LE bytes 36
  let decimals ← readU8 bytes 44
  let isInitializedRaw ← readU8 bytes 45
  let freezeAuthorityOption ← readU32LE bytes 46
  let freezeAuthority ← readBytes bytes 50 32
  pure {
    mintAuthorityOption
    mintAuthority
    supply
    decimals
    isInitializedRaw
    isInitialized := isInitializedRaw != 0
    freezeAuthorityOption
    freezeAuthority
  }

/-- Single shareholder entry in pump.fun `SharingConfig`. -/
structure Shareholder where
  pubkey : ByteArray
  bps : UInt16
  deriving BEq

/-- Decoded pump.fun `SharingConfig` account (this structure keeps the older name `FeeSharingConfig`). -/
structure FeeSharingConfig where
  active : Bool
  mint : ByteArray
  admin : ByteArray
  adminRevoked : Bool
  shareholders : List Shareholder
  deriving BEq

/-- Decode `count` consecutive 34-byte shareholder entries starting at `off`. -/
def decodeShareholders (bytes : ByteArray) (off : Nat) : Nat → Option (List Shareholder)
  | 0 => some []
  | count + 1 => do
    let pubkey ← readBytes bytes off 32
    let bps ← readU16LE bytes (off + 32)
    let rest ← decodeShareholders bytes (off + shareholderEntrySize) count
    pure ({ pubkey, bps } :: rest)

/--
Decode a pump.fun `SharingConfig` account from raw account bytes.
Exact byte offsets:
- `0..7`: discriminator `[216, 74, 9, 0, 56, 140, 93, 75]`
- `10`: `active` (u8)
- `11..42`: `mint` (32 bytes)
- `43..74`: `admin` (32 bytes)
- `75`: `adminRevoked` (u8)
- `76..79`: `shareholderCount` (u32 LE)
- `80..`: `shareholderCount` entries of 34 bytes (32B pubkey + u16 LE bps)
-/
def decodeFeeSharingConfig (bytes : ByteArray) : Option FeeSharingConfig := do
  if bytes.size < feeSharingHeaderSize then
    none
  if !bytesMatchAt bytes 0 feeSharingDiscriminator then
    none
  let activeByte ← readU8 bytes 10
  let mint ← readBytes bytes 11 32
  let admin ← readBytes bytes 43 32
  let adminRevokedByte ← readU8 bytes 75
  let count ← readU32LE bytes 76
  let countNat := count.toNat
  if countNat > maxShareholders then
    none
  if bytes.size < feeSharingHeaderSize + countNat * shareholderEntrySize then
    none
  let shareholders ← decodeShareholders bytes feeSharingHeaderSize countNat
  pure {
    active := activeByte != 0
    mint
    admin
    adminRevoked := adminRevokedByte != 0
    shareholders
  }

/-- Sum of basis points across a shareholder list (in unbounded `Nat`). -/
def totalBps : List Shareholder → Nat
  | [] => 0
  | s :: rest => s.bps.toNat + totalBps rest

theorem readBytes_size {bytes : ByteArray} {off len : Nat} {out : ByteArray}
    (h : readBytes bytes off len = some out) : out.size = len := by
  unfold readBytes at h
  split at h
  · rename_i hle
    injection h with hEq
    subst hEq
    simp [ByteArray.size_extract]
    omega
  · contradiction

end MintProof
