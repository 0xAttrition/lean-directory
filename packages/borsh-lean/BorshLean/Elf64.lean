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

/-- Header fields: `e_phoff`, `e_shoff`, `e_phentsize`, `e_phnum`, `e_shentsize`, `e_shnum`. -/
def phoff (b : ByteArray) : Nat := u64At b 32
def shoff (b : ByteArray) : Nat := u64At b 40
def phent (b : ByteArray) : Nat := u16At b 54
def phnum (b : ByteArray) : Nat := u16At b 56
def shent (b : ByteArray) : Nat := u16At b 58
def shnum (b : ByteArray) : Nat := u16At b 60

/-- End of program header `i`: `p_offset + p_filesz` when it is `PT_LOAD` (type 1), else 0. -/
def segEnd (b : ByteArray) (i : Nat) : Nat :=
  let e := phoff b + i * phent b
  if u32At b e = 1 then u64At b (e + 8) + u64At b (e + 32) else 0

/-- End of section header `i`: `sh_offset + sh_size`, or 0 for `SHT_NOBITS` (type 8). -/
def secEnd (b : ByteArray) (i : Nat) : Nat :=
  let e := shoff b + i * shent b
  if u32At b (e + 4) = 8 then 0 else u64At b (e + 24) + u64At b (e + 32)

/-- Largest `f i` for `i < n` (0 when `n = 0`). -/
def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => max (f i) (maxUpTo f i)

/-- End of a table of `num` entries of `ent` bytes at `off`; an empty table ends at 0. -/
def tableEnd (off num ent : Nat) : Nat := if num = 0 then 0 else off + num * ent

def phEnd (b : ByteArray) : Nat := tableEnd (phoff b) (phnum b) (phent b)
def shEnd (b : ByteArray) : Nat := tableEnd (shoff b) (shnum b) (shent b)

/-- The length the headers imply. All sums are in `Nat`, so offsets near `2^64` never wrap. -/
def impliedEnd (b : ByteArray) : Nat :=
  max 64 (max (phEnd b) (max (shEnd b) (max (maxUpTo (segEnd b) (phnum b)) (maxUpTo (secEnd b) (shnum b)))))

/-- The ELF length implied by the headers, or `none` when the input is rejected. -/
def extent (b : ByteArray) : Option Nat :=
  if !isElf64LE b then Option.none else
  if (phnum b ≠ 0 && phent b < 56) || (shnum b ≠ 0 && shent b < 64) || phEnd b > b.size ||
      shEnd b > b.size then
    Option.none
  else if impliedEnd b ≤ b.size then Option.some (impliedEnd b) else Option.none

/-- The checks `extent` makes before it computes a length: ELF64 little-endian, entry sizes big
    enough for the fields read, and both header tables inside the input. -/
def HeaderOk (b : ByteArray) : Prop :=
  isElf64LE b = true ∧ (phnum b ≠ 0 → 56 ≤ phent b) ∧ (shnum b ≠ 0 → 64 ≤ shent b) ∧
    phEnd b ≤ b.size ∧ shEnd b ≤ b.size

/-- `m` is at least the ELF header, both table ends, every `PT_LOAD` end among the `e_phnum`
    program headers and every non-`NOBITS` end among the `e_shnum` section headers. -/
def Covers (b : ByteArray) (m : Nat) : Prop :=
  64 ≤ m ∧ phEnd b ≤ m ∧ shEnd b ≤ m ∧ (∀ i, i < phnum b → segEnd b i ≤ m) ∧
    (∀ i, i < shnum b → secEnd b i ≤ m)

/-! ### Theorems -/

private theorem maxUpTo_ge (f : Nat → Nat) : ∀ n i, i < n → f i ≤ maxUpTo f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    simp only [maxUpTo]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
    · exact Nat.le_trans (maxUpTo_ge f n i h) (Nat.le_max_right _ _)
    · subst h; exact Nat.le_max_left _ _

private theorem maxUpTo_le (f : Nat → Nat) (m : Nat) : ∀ n, (∀ i, i < n → f i ≤ m) → maxUpTo f n ≤ m
  | 0, _ => Nat.zero_le _
  | n + 1, h => by
    simp only [maxUpTo]
    exact Nat.max_le.mpr ⟨h n (Nat.lt_succ_self n),
      maxUpTo_le f m n (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

/-- The implied length covers the header, both tables, every `PT_LOAD` and every section. -/
theorem impliedEnd_covers (b : ByteArray) : Covers b (impliedEnd b) := by
  unfold Covers impliedEnd
  refine ⟨by omega, by omega, by omega, fun i hi => ?_, fun i hi => ?_⟩
  · have := maxUpTo_ge (segEnd b) _ i hi; omega
  · have := maxUpTo_ge (secEnd b) _ i hi; omega

/-- The implied length is the least number that covers all of them. -/
theorem impliedEnd_least (b : ByteArray) (m : Nat) (h : Covers b m) : impliedEnd b ≤ m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := maxUpTo_le _ _ _ h4
  have := maxUpTo_le _ _ _ h5
  unfold impliedEnd; omega

/-- `extent` returns `n` exactly when the header checks pass, `n` is the implied length, and
    the input holds `n` bytes. -/
theorem extent_eq_some_iff (b : ByteArray) (n : Nat) :
    extent b = Option.some n ↔ HeaderOk b ∧ n = impliedEnd b ∧ n ≤ b.size := by
  unfold extent HeaderOk
  by_cases he : isElf64LE b = true
  · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hc : ((phnum b ≠ 0 && decide (phent b < 56)) || (shnum b ≠ 0 && decide (shent b < 64)) ||
        decide (phEnd b > b.size) || decide (shEnd b > b.size)) = true
    · simp only [hc, ↓reduceIte, reduceCtorEq, false_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      split
      · simp only [Option.some.injEq]; omega
      · simp only [reduceCtorEq, false_iff]; omega
  · simp only [he, Bool.not_false, ↓reduceIte, reduceCtorEq, false_and]

/-- What `extent` is: it returns `n` exactly when the header checks pass, `n` covers the ELF
    header, both header tables, every `PT_LOAD` `p_offset + p_filesz` and every non-`NOBITS`
    `sh_offset + sh_size`, no smaller number does, and the input holds `n` bytes. -/
theorem extent_spec (b : ByteArray) (n : Nat) :
    extent b = Option.some n ↔
      HeaderOk b ∧ Covers b n ∧ (∀ m, Covers b m → n ≤ m) ∧ n ≤ b.size := by
  rw [extent_eq_some_iff]
  constructor
  · rintro ⟨hok, rfl, hs⟩
    exact ⟨hok, impliedEnd_covers b, impliedEnd_least b, hs⟩
  · rintro ⟨hok, hc, hl, hs⟩
    exact ⟨hok, Nat.le_antisymm (hl _ (impliedEnd_covers b)) (impliedEnd_least b n hc), hs⟩

/-- `extent` rejects exactly the inputs that fail a header check or are shorter than the
    implied length. -/
theorem extent_eq_none_iff (b : ByteArray) :
    extent b = Option.none ↔ ¬ HeaderOk b ∨ b.size < impliedEnd b := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have hok : HeaderOk b := Classical.byContradiction fun ho => hn (Or.inl ho)
    have hs : impliedEnd b ≤ b.size := Nat.le_of_not_lt fun hl => hn (Or.inr hl)
    rw [(extent_eq_some_iff b _).mpr ⟨hok, rfl, hs⟩] at h
    contradiction
  · intro h
    cases e : extent b with
    | none => rfl
    | some n =>
      obtain ⟨hok, rfl, hs⟩ := (extent_eq_some_iff b n).mp e
      rcases h with h | h
      · exact absurd hok h
      · exact absurd hs (Nat.not_le_of_lt h)

/-- Whenever `extent` returns a length, the input holds that many bytes. -/
theorem extent_le_size (b : ByteArray) (n : Nat) (h : extent b = Option.some n) : n ≤ b.size :=
  ((extent_eq_some_iff b n).mp h).2.2

/-- Whenever `extent` returns a length, it covers at least the 64-byte ELF header. -/
theorem extent_ge_header (b : ByteArray) (n : Nat) (h : extent b = Option.some n) : 64 ≤ n :=
  ((extent_spec b n).mp h).2.1.1

/-- A header table that runs past the input is rejected (its end is a `Nat`, never wrapped). -/
theorem extent_rejects_table_past_input (b : ByteArray) (h : b.size < phEnd b ∨ b.size < shEnd b) :
    extent b = Option.none := by
  rw [extent_eq_none_iff]
  left; intro ⟨_, _, _, h1, h2⟩; omega

/-- A `PT_LOAD` segment whose `p_offset + p_filesz` runs past the input is rejected. -/
theorem extent_rejects_segment_past_input (b : ByteArray) (i : Nat) (hi : i < phnum b)
    (h : b.size < segEnd b i) : extent b = Option.none := by
  rw [extent_eq_none_iff]
  right; have := (impliedEnd_covers b).2.2.2.1 i hi; omega

/-- A section whose `sh_offset + sh_size` runs past the input is rejected. -/
theorem extent_rejects_section_past_input (b : ByteArray) (i : Nat) (hi : i < shnum b)
    (h : b.size < secEnd b i) : extent b = Option.none := by
  rw [extent_eq_none_iff]
  right; have := (impliedEnd_covers b).2.2.2.2 i hi; omega

/-- A `PT_LOAD` segment whose `p_offset + p_filesz` is `2^64` or more (it would wrap in 64-bit
    arithmetic) is rejected for any input under `2^64` bytes. -/
theorem extent_rejects_wrapping_segment (b : ByteArray) (i : Nat) (hs : b.size < 2 ^ 64)
    (hi : i < phnum b) (h : 2 ^ 64 ≤ segEnd b i) : extent b = Option.none :=
  extent_rejects_segment_past_input b i hi (Nat.lt_of_lt_of_le hs h)

/-- A section whose `sh_offset + sh_size` is `2^64` or more is rejected for any input under
    `2^64` bytes. -/
theorem extent_rejects_wrapping_section (b : ByteArray) (i : Nat) (hs : b.size < 2 ^ 64)
    (hi : i < shnum b) (h : 2 ^ 64 ≤ secEnd b i) : extent b = Option.none :=
  extent_rejects_section_past_input b i hi (Nat.lt_of_lt_of_le hs h)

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
