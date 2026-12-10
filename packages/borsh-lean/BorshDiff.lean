import BorshLean

/-!
  Differential harness: for each file argument, print one tab-separated line with the
  ProgramData header decode of its first 45 bytes, the ELF extent of the bytes after them, and
  the ELF extent of the whole file. The JS mirror in src/index.mjs prints the same lines.
  `borsh-diff --packed <file>` reads many inputs from one file instead, each a u32 LE length then
  that many bytes, and names them `#0`, `#1`, ...
-/

open BorshLean

def hex (bs : List UInt8) : String :=
  String.join (bs.map fun b =>
    let d := "0123456789abcdef".toList
    String.ofList [d[b.toNat / 16]!, d[b.toNat % 16]!])

def opt : Option Nat → String
  | some n => toString n
  | none => "none"

def line (path : String) (b : ByteArray) : String :=
  let pd := match Solana.ProgramData.decode (b.extract 0 45).toList with
    | some (h, _) =>
      s!"slot={h.slot.toNat} authority={match h.authority with | some pk => hex pk.bytes | none => "none"}"
    | none => "none"
  s!"{path}\t{pd}\t{opt (Elf64.extent (b.extract 45 b.size))}\t{opt (Elf64.extent b)}"

partial def packed (b : ByteArray) (o i : Nat) : IO Unit := do
  if o + 4 ≤ b.size then
    let n := Elf64.u32At b o
    IO.println (line s!"#{i}" (b.extract (o + 4) (o + 4 + n)))
    packed b (o + 4 + n) (i + 1)

def main : List String → IO Unit
  | ["--packed", path] => do packed (← IO.FS.readBinFile path) 0 0
  | args => do
    for path in args do
      IO.println (line path (← IO.FS.readBinFile path))
