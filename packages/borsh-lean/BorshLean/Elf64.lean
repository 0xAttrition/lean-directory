/-!
  BorshLean.Elf64

  The file length an ELF64 little-endian image implies by its own headers: the largest of the
  64-byte ELF header, the end of the program-header table, the end of the section-header table,
  and the end of every `PT_LOAD` segment (`p_offset + p_filesz`) and every section that has
  file bytes (`sh_offset + sh_size`, skipping `SHT_NOBITS`). Solana programs sit in an account
  padded with zeros, so this length says where the ELF ends.

  `extent` rejects anything that is not ELF64 little-endian, a table entry size too small for
  its fields, a table that runs past the input, and an implied length larger than the input.
-/

namespace BorshLean.Elf64

/-- Little-endian unsigned reads at a byte offset (out-of-range bytes read as 0). -/
def u16At (b : ByteArray) (o : Nat) : Nat := b[o]!.toNat + b[o + 1]!.toNat * 256
def u32At (b : ByteArray) (o : Nat) : Nat := u16At b o + u16At b (o + 2) * 65536
def u64At (b : ByteArray) (o : Nat) : Nat := u32At b o + u32At b (o + 4) * 4294967296

/-- At least 64 bytes, the `\x7fELF` magic, class 2 (64-bit) and data 1 (little-endian). -/
def isElf64LE (b : ByteArray) : Bool :=
  decide (64 ≤ b.size) && b[0]! == 0x7f && b[1]! == 0x45 && b[2]! == 0x4c && b[3]! == 0x46 &&
    b[4]! == 2 && b[5]! == 1

/-- Largest `p_offset + p_filesz` over the first `n` program headers that are `PT_LOAD` (type 1). -/
def loadEnd (b : ByteArray) (off ent : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let e := off + i * ent
    max (if u32At b e = 1 then u64At b (e + 8) + u64At b (e + 32) else 0) (loadEnd b off ent i)

/-- Largest `sh_offset + sh_size` over the first `n` section headers, skipping `SHT_NOBITS` (type 8). -/
def sectionEnd (b : ByteArray) (off ent : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 =>
    let e := off + i * ent
    max (if u32At b (e + 4) = 8 then 0 else u64At b (e + 24) + u64At b (e + 32)) (sectionEnd b off ent i)

/-- End of a table of `num` entries of `ent` bytes at `off`; an empty table ends at 0. -/
def tableEnd (off num ent : Nat) : Nat := if num = 0 then 0 else off + num * ent

/-- The ELF length implied by the headers, or `none` when the input is rejected. -/
def extent (b : ByteArray) : Option Nat :=
  if !isElf64LE b then Option.none else
  let phoff := u64At b 32
  let shoff := u64At b 40
  let phent := u16At b 54
  let phnum := u16At b 56
  let shent := u16At b 58
  let shnum := u16At b 60
  let phEnd := tableEnd phoff phnum phent
  let shEnd := tableEnd shoff shnum shent
  if (phnum ≠ 0 && phent < 56) || (shnum ≠ 0 && shent < 64) || phEnd > b.size || shEnd > b.size then
    Option.none
  else
    let n := max 64 (max phEnd (max shEnd
      (max (loadEnd b phoff phent phnum) (sectionEnd b shoff shent shnum))))
    if n ≤ b.size then Option.some n else Option.none

/-! ### Theorems -/

/-- Whenever `extent` returns a length, the input holds that many bytes. -/
theorem extent_le_size (b : ByteArray) (n : Nat) (h : extent b = Option.some n) : n ≤ b.size := by
  unfold extent at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · split at h
      · cases h; assumption
      · contradiction

/-- Whenever `extent` returns a length, it covers at least the 64-byte ELF header. -/
theorem extent_ge_header (b : ByteArray) (n : Nat) (h : extent b = Option.some n) : 64 ≤ n := by
  unfold extent at h
  split at h
  · contradiction
  · dsimp only at h
    split at h
    · contradiction
    · split at h
      · cases h; exact Nat.le_max_left _ _
      · contradiction

/-- Anything that is not ELF64 little-endian (wrong magic, 32-bit, big-endian, under 64 bytes) is rejected. -/
theorem extent_rejects_non_elf (b : ByteArray) (h : isElf64LE b = false) : extent b = Option.none := by
  simp [extent, h]

theorem extent_rejects_short (b : ByteArray) (h : b.size < 64) : extent b = Option.none := by
  apply extent_rejects_non_elf
  simp [isElf64LE]
  omega

theorem extent_rejects_elf32 (b : ByteArray) (h : b[4]! ≠ 2) : extent b = Option.none := by
  apply extent_rejects_non_elf
  simp [isElf64LE, h]

theorem extent_rejects_big_endian (b : ByteArray) (h : b[5]! ≠ 1) : extent b = Option.none := by
  apply extent_rejects_non_elf
  simp [isElf64LE, h]

end BorshLean.Elf64
