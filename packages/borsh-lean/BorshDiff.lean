import BorshLean

/-!
  Differential harness: for each file argument, print one tab-separated line with the
  ProgramData header decode of its first 45 bytes, the ELF extent of the bytes after them, and
  the ELF extent of the whole file. The JS mirror in src/index.mjs prints the same lines.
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

def main (args : List String) : IO Unit := do
  for path in args do
    IO.println (line path (← IO.FS.readBinFile path))
