/- Bounty audit, run by scripts/check-bounty.mjs as `lean --run bounty-audit.lean <nonce> <theorem> <proofModule>
<expectedModule> <trustedModules> <oleanRoot>...`, where <trustedModules> is `-` or the bounty's comma-separated
trusted_native_modules (fund policy, 17 Dec 2026). It imports only Lean itself; the submission (`<proofModule>`) and the published
statement elaborated with `sorry` in a job that never saw the submission (`<expectedModule>`) load inside main through
importModules with extensions off, so no [init] code runs and no precomputed axiom table is read. Each is loaded into
its own environment, since both declare the theorem. Every marker line carries the nonce, which only the caller knows. -/
import Lean
open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms under `c`, from the declarations' own types and values. -/
partial def axiomsOf (env : Environment) (c : Name) : StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).find? c then return s
  modify (·.insert c {})
  let some ci := env.find? c | return {}
  let mut s : NameSet := if ci matches .axiomInfo _ then ({} : NameSet).insert c else {}
  let mut used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  if let .inductInfo v := ci then used := used ++ v.ctors.toArray
  for d in used do
    for a in ← axiomsOf env d do s := s.insert a
  modify (·.insert c s)
  return s

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

/-- A name of the form `<decl>._native.native_decide.ax_<digits and _>`: what `native_decide` adds per use
(Lean.Meta.nativeEqTrue). `bv_decide`'s `_native.bv_decide.ax_*` and `Lean.ofReduceBool` do not match. -/
def isNativeDecideName : Name → Bool
  | .str (.str (.str _ "_native") "native_decide") s =>
    match s.toList with
    | 'a' :: 'x' :: '_' :: rest => !rest.isEmpty && rest.all fun c => c.isDigit || c == '_'
    | _ => false
  | _ => false

def isCore (m : Name) : Bool := [`Init, `Std, `Lean].contains m.getRoot

/-- Constants whose compiled code is not their kernel body: every `implemented_by`, `extern` on anything but an `opaque`
(whose body the kernel cannot unfold), declared outside Init, Std and Lean, and the source of every `@[csimp]` lemma
declared there, core function or not (the compiler runs the lemma's target in its place). native_decide runs the
compiled code, so a lemma it decides over one of them can be false in the logic. -/
def compiledOverrides (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for i in [0:env.header.moduleNames.size] do
    unless isCore env.header.moduleNames[i]! do
      for (n, _) in Compiler.implementedByAttr.ext.getModuleEntries env i do s := s.insert n
      for (n, _) in externAttr.ext.getModuleEntries env i do
        unless env.find? n matches some (.opaqueInfo _) do s := s.insert n
      for e in Compiler.CSimp.ext.ext.getModuleEntries env i do
        match e with
        | .global x | .scoped _ x => s := s.insert x.fromDeclName
  return s

/-- The first constant of `bad` that `e` reaches through types, values and constructors. Core modules are not
entered: they cannot name a target constant. -/
def reachesOverride (env : Environment) (bad : NameSet) (e : Expr) : Option Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := e.getUsedConstants.toList
  while true do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      if bad.contains c then return some c
      if (moduleOf env c).any isCore then continue
      let some ci := env.find? c | continue
      let ctors := match ci with | .inductInfo v => v.ctors | _ => []
      todo := ci.type.getUsedConstants.toList ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD [] ++ ctors ++ todo
  return none

/-- Why the axiom `a`, declared in trusted module `m`, is not one native_decide made and the bounty can trust, or
`none`: declared in `m` (by the environment, never its name), named as native_decide names them, asserting `e = true`
for a closed Bool `e` that reaches no compiled override, with its declaration range on the `native_decide` token
itself (one line, 13 columns, range and selection range equal; a hand-written `axiom` command's range covers the
command). -/
def notNative (env : Environment) (bad : NameSet) (ranges : NameMap DeclarationRanges) (m a : Name) : Option String :=
  match env.find? a with
  | some (.axiomInfo v) =>
    if moduleOf env a != some m then some "module"
    else if !isNativeDecideName a then some "name"
    else if v.type.hasLooseBVars || !(match v.type.eq? with
        | some (α, _, rhs) => α.isConstOf ``Bool && rhs.isConstOf ``Bool.true
        | none => false) then some "type"
    else match ranges.find? a with
      | none => some "range"
      | some r =>
        let (p, q) := (r.range.pos, r.range.endPos)
        if !(p == r.selectionRange.pos && q == r.selectionRange.endPos && p.line == q.line && q.column == p.column + 13) then some "range"
        else (reachesOverride env bad v.type).map (s!"compiled:{·}")
  | _ => some "not-an-axiom"

/-- `none` when every constant reachable from `roots` names the same declaration in both environments: one from
the same module outside the two bounty modules, or a definition each bounty module declares (an auxiliary `match_N`
the statement elaborated to) with equal universe names, type and value. Otherwise the first constant that differs. -/
def firstDifference (envP envE : Environment) (pm em : Name) (roots : List Name) : Option Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while true do
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      match moduleOf envP c, moduleOf envE c, envP.find? c, envE.find? c with
      | some a, some b, some (.defnInfo x), some (.defnInfo y) =>
        if a == pm && b == em then
          unless x.levelParams == y.levelParams && x.type == y.type && x.value == y.value do return some c
          todo := x.type.getUsedConstants.toList ++ x.value.getUsedConstants.toList ++ todo
        else if a != b || a == pm || b == em then return some c
      | some a, some b, some _, some _ =>
        if a != b || a == pm || b == em then return some c
      | _, _, _, _ => return some c
  return none

/-- Preflight only (bounty-preflight.mjs), never the audit: `eval <nonce> <trustedModules> <oleanRoot>...` loads the
trusted modules in full, initializers on (preflight already runs target code), and for each axiom they declare that is
named and shaped as native_decide's compiles and evaluates its `e` as native_decide did. `EVAL <true|false|error> <name>`. -/
unsafe def evalMain (nonce trustedS : String) (roots : List String) : IO UInt32 := do
  enableInitializersExecution
  searchPathRef.set ((← findSysroot) / "lib" / "lean" :: roots.map System.FilePath.mk)
  let trusted := (trustedS.splitOn ",").map String.toName
  let env ← importModules (trusted.toArray.map ({ module := · })) {} (loadExts := true)
  let say (s : String) : IO Unit := IO.println s!"LDB {nonce} {s}"
  let mut k := 0
  for m in trusted do
    let some i := env.header.moduleNames.idxOf? m | continue
    for c in env.header.moduleData[i]!.constNames do
      let some (.axiomInfo v) := env.find? c | continue
      let some (_, e, _) := v.type.eq? | continue
      k := k + 1
      let aux := Name.mkSimple s!"_ldb_eval_{k}"
      let act : CoreM Bool := do
        modifyEnv (markMeta · aux)
        withOptions (Elab.async.set · false) do
        withOptions (Compiler.compiler.postponeCompile.set · false) do
        withOptions (Compiler.compiler.relaxedMetaCheck.set · true) do
          addAndCompile (.defnDecl { name := aux, levelParams := v.levelParams, type := mkConst ``Bool, value := e, hints := .abbrev, safety := .safe })
        evalConst Bool aux
      let r ← (act.toIO' { fileName := "<preflight>", fileMap := default } { env }).toBaseIO
      say s!"EVAL {match r with | .ok true => "true" | .ok false => "false" | .error _ => "error"} {c}"
  say "DONE"
  return 0

def main (args : List String) : IO UInt32 := do
  if let "eval" :: nonce :: trustedS :: roots := args then return ← unsafe evalMain nonce trustedS roots
  let nonce :: thm :: pmS :: emS :: trustedS :: roots := args | throw <| IO.userError "usage: bounty-audit nonce theorem proofModule expectedModule trustedModules root..."
  if ← isInitializerExecutionEnabled then throw <| IO.userError "initializer execution is on: refusing to import"
  searchPathRef.set ((← findSysroot) / "lib" / "lean" :: roots.map System.FilePath.mk)
  let t := thm.toName
  let pm := pmS.toName
  let em := emS.toName
  let trusted : List Name := if trustedS == "-" then [] else (trustedS.splitOn ",").map String.toName
  let say (s : String) : IO Unit := IO.println s!"LDB {nonce} {s}"
  let envE ← importModules #[{ module := em }] {} (loadExts := false)
  let envP ← importModules #[{ module := pm }] {} (loadExts := false)
  say s!"IMPORTS_EXPECTED {envP.header.moduleNames.contains em}"
  -- Every axiom each trusted module declares: NATIVE (trusted, with its range for preflight's source check) or REFUSED.
  let bad := compiledOverrides envP
  let mut trustedAx : NameSet := {}
  let mut total := 0
  for m in trusted do
    match envP.header.moduleNames.idxOf? m with
    | none => say s!"TMODULE {m} missing"
    | some i =>
      say s!"TMODULE {m} present"
      let ranges : NameMap DeclarationRanges := (declRangeExt.getModuleEntries envP i).foldl (fun acc (n, r) => acc.insert n r) {}
      for c in envP.header.moduleData[i]!.constNames do
        if envP.find? c matches some (.axiomInfo _) then
          total := total + 1
          match notNative envP bad ranges m c with
          | none =>
            trustedAx := trustedAx.insert c
            let r := (ranges.find? c).get!
            say s!"NATIVE {m} {r.range.pos.line} {r.range.pos.column} {(toString (envP.find? c).get!.type).quote} {c}"
          | some why => say s!"REFUSED {m} {why} {c}"
  say s!"TRUSTED_COUNT {trustedAx.toList.length} {total}"
  match envP.find? t with
  | none => say "FOUND none -"
  | some ci =>
    let kind := match ci with
      | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | _ => "other"
    say s!"FOUND {kind} {(moduleOf envP t).getD `none}"
    let same : String := match envE.find? t with
      | some (.thmInfo e) =>
        if moduleOf envE t != some em then "false expected-module"
        else if ci.levelParams != e.levelParams then "false universe-parameters"
        else if ci.type != e.type then "false type"
        else match firstDifference envP envE pm em ci.type.getUsedConstants.toList with
          | none => "true -"
          | some c => s!"false {c}"
      | _ => "false expected-missing"
    say s!"SAME {same}"
    let (axs, _) := (axiomsOf envP t).run {}
    let (nat, rest) := axs.toList.partition trustedAx.contains
    say s!"AXIOMS {",".intercalate (rest.map toString)}"
    say s!"TRUSTED {",".intercalate (nat.map toString)}"
  -- Every declaration of the submission, used or not: an unused sorry or a local axiom fails the check.
  match envP.header.moduleNames.idxOf? pm with
  | none => say "MODULE missing"
  | some i =>
    let mut cache : NameMap NameSet := {}
    for name in envP.header.moduleData[i]!.constNames do
      let (axs, c) := (axiomsOf envP name).run cache
      cache := c
      for a in axs do
        unless allowed.contains a || trustedAx.contains a do say s!"BAD {name} {a}"
    for (decl, _) in regularInitAttr.ext.getModuleEntries envP i ++ builtinInitAttr.ext.getModuleEntries envP i do
      say s!"INIT {decl}"
  say "DONE"
  return 0
