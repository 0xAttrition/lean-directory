/- Statement and axiom audit, run after `lake build` with `lake env lean --run Audit.lean <short>...`.
Loads the `Bridge` and `Expected` oleans as data (no environment extensions, no initializers), so code
in user proof files cannot run here or influence the result. For each obligation it checks that
`ProveBridge.<short>` is a theorem whose type is structurally equal to `Expected.<short>`, which was
elaborated in a module that never imports user proofs, and recomputes its axioms from the kernel
declarations without the precomputed axiom cache. It also reports the axioms of every declaration in
the builder proof modules together, so an unused `sorry` there is caught without relying on warnings. -/
import Lean
open Lean

/-- Axioms reachable from `roots`, walking every constant's type and value directly. -/
partial def axiomsOf (env : Environment) (roots : List Name) : List Name := Id.run do
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  let mut todo := roots
  while true do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      match env.find? c with
      | some (.axiomInfo v) => axs := axs.insert c; todo := v.type.getUsedConstants.toList ++ todo
      | some (.defnInfo v) => todo := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ todo
      | some (.thmInfo v) => todo := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ todo
      | some (.opaqueInfo v) => todo := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ todo
      | some (.inductInfo v) => todo := v.type.getUsedConstants.toList ++ v.ctors ++ todo
      | some ci => todo := ci.type.getUsedConstants.toList ++ todo
      | none => pure ()
  return axs.toList.mergeSort (fun a b => a.toString ≤ b.toString)

/-- `x` with constants under `ProveBridge` (auxiliary `match_N` definitions, which Lean shares between
theorems of the same file) renamed under `Expected`. -/
def rename (x : Expr) : Expr :=
  x.replace fun
    | .const c ls => if (`ProveBridge).isPrefixOf c then some (.const (c.replacePrefix `ProveBridge `Expected) ls) else none
    | _ => none

/-- Same statement: equal types once auxiliary names are aligned, and every auxiliary definition the
statement uses is a definition equal to its counterpart under `Expected`. -/
def sameStatement (env : Environment) (b e : Name) : Bool :=
  match env.find? b, env.find? e with
  | some (.thmInfo tb), some (.thmInfo te) =>
    tb.levelParams.isEmpty && te.levelParams.isEmpty && rename tb.type == te.type &&
      (tb.type.getUsedConstants.filter (`ProveBridge).isPrefixOf).all fun c =>
        match env.find? c, env.find? (c.replacePrefix `ProveBridge `Expected) with
        | some (.defnInfo x), some (.defnInfo y) =>
          (x.value.getUsedConstants.all fun d => !(`ProveBridge).isPrefixOf d) &&
            rename x.type == y.type && rename x.value == y.value
        | _, _ => false
  | _, _ => false

/-- Every constant declared in a builder proof module (`UserProofs.*`), used or not. -/
def userConstants (env : Environment) : List Name :=
  env.constants.map₁.fold (init := []) fun acc c _ =>
    match env.getModuleIdxFor? c with
    | some i => if (`UserProofs).isPrefixOf env.header.moduleNames[i.toNat]! then c :: acc else acc
    | none => acc

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Bridge }, { module := `Expected }] {} 0
  for s in args do
    let b := Name.mkStr `ProveBridge s
    let e := Name.mkStr `Expected s
    let same := sameStatement env b e
    let axs := if (env.find? b).isSome then axiomsOf env [b] else []
    IO.println s!"@@AUDIT@@ {s} {same} {",".intercalate (axs.map toString)}"
  -- A `sorry` or extra axiom anywhere in a proof file fails the run, even in a theorem no obligation uses.
  let user := axiomsOf env (userConstants env)
  IO.println s!"@@AUDIT_USER@@ {",".intercalate (user.map toString)}"
  return 0
