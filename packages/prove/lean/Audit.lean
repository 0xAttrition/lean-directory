/- Statement and axiom audit, run after `lake build` with `lake env lean --run Audit.lean <short>...`.
Loads the `Bridge` and `Expected` oleans as data (no environment extensions, no initializers), so code
in user proof files cannot run here or influence the result. For each obligation it checks that
`ProveBridge.<short>` is a theorem whose type is structurally equal to `Expected.<short>`, which was
elaborated in a module that never imports user proofs, and recomputes its axioms from the kernel
declarations without the precomputed axiom cache. It also reports the axioms of every declaration in
the builder proof modules and the author spec module (`CustomSpec`) together, so an unused `sorry` there
is caught without relying on warnings. An argument `<short>=<Lean name>` (author specs only) also reports
whether `Expected.<short>`'s statement mentions that function: a mention check, never a vacuity check. -/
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

/-- True when `c` was declared in a module under `pre`. -/
def inModule (env : Environment) (pre c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | some i => pre.isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

/-- Every constant declared in a builder proof module (`UserProofs.*`) or the author spec module
(`CustomSpec`), used or not. -/
def userConstants (env : Environment) : List Name :=
  env.constants.map₁.fold (init := []) fun acc c _ =>
    if inModule env `UserProofs c || inModule env `CustomSpec c then c :: acc else acc

/-- True when `target` occurs in the type of `root`, directly or through the types and bodies of the
`CustomSpec` definitions it uses. It says only that the statement mentions the function: `f x = f x` passes. -/
partial def mentions (env : Environment) (root target : Name) : Bool := Id.run do
  let some ci := env.find? root | return false
  let mut seen : NameSet := {}
  let mut todo := ci.type.getUsedConstants.toList
  while true do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if c == target then return true
      if seen.contains c || !inModule env `CustomSpec c then continue
      seen := seen.insert c
      match env.find? c with
      | some (.defnInfo v) => todo := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ todo
      | some d => todo := d.type.getUsedConstants.toList ++ todo
      | none => pure ()
  return false

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Bridge }, { module := `Expected }] {} 0
  for arg in args do
    let (s, ref) := match arg.splitOn "=" with
      | [s, t] => (s, some t.toName)
      | _ => (arg, none)
    let b := Name.mkStr `ProveBridge s
    let e := Name.mkStr `Expected s
    let same := sameStatement env b e
    let axs := if (env.find? b).isSome then axiomsOf env [b] else []
    IO.println s!"@@AUDIT@@ {s} {same} {",".intercalate (axs.map toString)}"
    if let some t := ref then IO.println s!"@@AUDIT_REF@@ {s} {mentions env e t}"
  -- A `sorry` or extra axiom anywhere in a proof file or the author spec file fails the run, even in a
  -- declaration no obligation uses.
  let user := axiomsOf env (userConstants env)
  IO.println s!"@@AUDIT_USER@@ {",".intercalate (user.map toString)}"
  return 0
