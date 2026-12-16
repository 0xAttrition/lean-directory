// Audit policy 5 on the real toolchain (v4.36.0): an [init] that only registers an extension is accepted, everything
// else stays refused; a `module` file's parts must agree and hooks are listed or refused (holes 1 and 2 of the 16 Dec
// review). Each fixture is a small Lean project. Heavy (lake builds, leanchecker), so gated and serial:
//   LD_AUDIT_LIVE=1 node --test --test-concurrency=1 scripts/test/live-audit-policy-5.test.mjs
// LD_AUDIT_MODULE=<path> runs the same tests against another copy of audit-listing.mjs (the policy 4 one, say).
import { after, before, describe, test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { freemem, homedir, tmpdir } from 'node:os';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const LIVE = process.env.LD_AUDIT_LIVE === '1';
const { audit } = await import(process.env.LD_AUDIT_MODULE ? pathToFileURL(resolve(process.env.LD_AUDIT_MODULE)).href : '../audit-listing.mjs');

const bin = (tool) => (process.platform === 'win32' ? join(homedir(), '.elan', 'bin', `${tool}.exe`) : tool);
const env = { ...process.env };
delete env.LEAN_PATH;
const lib = (dir) => join(dir, '.lake', 'build', 'lib', 'lean');
const TC = 'leanprover/lean4:v4.36.0\n';
const EXT = 'SimpleScopedEnvExtension Nat Nat';
const PLUS = '{ initial := 0, addEntry := fun s n => s + n }';

describe('audit policy 5: [init] that only registers an extension', { skip: !LIVE && 'set LD_AUDIT_LIVE=1 (real lake builds, serial)' }, () => {
  let tmp, pass, fail, holes, pwned, hookPwned;
  const write = (d, files) => {
    for (const [f, text] of Object.entries(files)) {
      mkdirSync(join(d, f, '..'), { recursive: true });
      writeFileSync(join(d, f), text);
    }
  };
  const build = (d) => {
    const b = spawnSync(bin('lake'), ['build'], { cwd: d, encoding: 'utf8', env, maxBuffer: 64 * 1024 * 1024 });
    assert.equal(b.status, 0, `${b.stdout}${b.stderr}`);
  };
  const artifact = (name, src) => {
    const out = join(tmp, 'art', name);
    cpSync(join(src, 'lean-toolchain'), join(out, 'lean-toolchain'));
    cpSync(lib(src), lib(out), { recursive: true });
    writeFileSync(join(out, 'lake-manifest.json'), JSON.stringify({ version: '1.1.0', packages: [] }));
    return out;
  };

  before(() => {
    assert.ok(freemem() > 1500 * 2 ** 20, `only ${Math.round(freemem() / 2 ** 20)} MB free: need 1500 MB for lake build`);
    tmp = mkdtempSync(join(tmpdir(), 'ld-ap5-live-'));
    pwned = join(tmp, 'P5-PWNED.txt');
    const s = (d) => join(tmp, 'src', d);
    // The shapes lean-svm b271b4c uses (Verify/SymExecRules, HandlerStepAuto, UInt64ArithAuto), the plain one, and
    // registerSimpAttr. Use.lean applies the attributes, so the .olean files carry entries that addEntry reads on import.
    write(s('pass'), {
      'lean-toolchain': TC,
      'lakefile.toml': 'name = "p5pass"\ndefaultTargets = ["P5Pass"]\n\n[[lean_lib]]\nname = "P5Pass"\n',
      'P5Pass.lean': 'import P5Pass.Simple\nimport P5Pass.Attr\nimport P5Pass.Simp\nimport P5Pass.RegSimp\nimport P5Pass.Use\nimport P5Pass.Hooks\nimport P5Pass.Mod\nimport P5Pass.Loop\ntheorem P5Pass.t : True := trivial\n',
      // Array loops and indexing, which the 4.29+ compiler reads with its borrowed primitives (Array.ugetBorrowed,
      // getInternalBorrowed, get!InternalBorrowed), as in lean-svm's HandlerStepAuto and UInt64ArithAuto.
      'P5Pass/Loop.lean': [
        'import Lean', 'open Lean',
        'def p5Sum (xs : Array Nat) : Nat := Id.run do', '  let mut s := xs[0]!', '  for x in xs do s := s + x',
        '  for i in [0:xs.size] do', '    if h : i < xs.size then s := s + xs[i]', '  return s',
        'initialize p5LoopExt : SimpleScopedEnvExtension Nat Nat ←',
        '  registerSimpleScopedEnvExtension { initial := p5Sum #[1, 2, 3], addEntry := fun s n => p5Sum #[s, n] }', '',
      ].join('\n'),
      // Hooks of the kinds lean-svm and percolator-lean use: syntax, macros and elaborators on their own syntax,
      // notation (an app_unexpander keyed by a toolchain constant), a syntax category and csimp between own constants.
      'P5Pass/Hooks.lean': [
        'import Lean', 'open Lean Elab Tactic',
        'syntax (name := p5tac) "p5_tac" : tactic', 'macro_rules | `(tactic| p5_tac) => `(tactic| trivial)',
        'elab "p5_elab" : tactic => pure ()', 'macro "p5_mac" : term => `(1)',
        'notation "⟪" a "⟫" => Nat.succ a', 'infixl:65 " +++ " => Nat.add', 'declare_syntax_cat p5cat',
        'def p5Spec (n : Nat) : Nat := n', 'def p5Impl (n : Nat) : Nat := n', '@[csimp] theorem p5_csimp : @p5Spec = @p5Impl := rfl',
        'example : True := by p5_tac', '',
      ].join('\n'),
      // A `module` file as the toolchain builds it: theorems and unexposed definitions exported as axioms.
      'P5Pass/Mod.lean': 'module\npublic def p5ModF : Nat := 1\n@[expose] public def p5ModG : Nat := 2\npublic theorem p5ModT : p5ModG = 2 := rfl\npublic partial def p5ModLoop (n : Nat) : Nat := p5ModLoop n\ndef p5ModPriv : Nat := 3\n',
      'P5Pass/Simple.lean': `import Lean\nopen Lean\ninitialize simpleExt : ${EXT} ←\n  registerSimpleScopedEnvExtension ${PLUS}\n`,
      'P5Pass/Attr.lean': [
        'import Lean', 'open Lean Meta', 'namespace P5Pass.Attr',
        'partial def headOf : Expr → Name', '  | .app f _ => headOf f', '  | .const n _ => n', '  | _ => .anonymous',
        'private def coreRules : List (Name × Name) := [(`a, `b), (`c, `d)]',
        'initialize ruleExt : SimpleScopedEnvExtension (Name × Name) (Std.HashMap Name Name) ← do',
        '  let ext ← registerSimpleScopedEnvExtension { initial := .ofList coreRules, addEntry := fun m (h, t) => m.insert h t }',
        '  registerBuiltinAttribute {', '    name := `p5_rule', '    descr := "p5 rule"',
        '    add := fun decl _ kind => MetaM.run\' do', '      let info ← getConstInfo decl',
        // a closed continuation, which the compiler hoists into the initializer and hands to add (HandlerStepAuto.specs)
        '      forallTelescope info.type fun xs _ => do', '        let some x := xs.back? | return',
        '        unless (← inferType x).isApp do throwError "p5_rule needs an applied last premise"',
        '      ext.add (headOf info.type, decl) kind', '  }',
        '  return ext', 'end P5Pass.Attr', '',
      ].join('\n'),
      'P5Pass/Simp.lean': [
        'import Lean', 'open Lean Meta', 'namespace P5Pass.Simp',
        'private def baseRules : SimpTheorems := [``Nat.add_zero, ``Nat.zero_add].foldl (fun s n => s.addDeclToUnfoldCore n) {}',
        'initialize normExt : SimpExtension ← do',
        '  let ext ← registerSimpleScopedEnvExtension { initial := baseRules, addEntry := SimpTheorems.addSimpEntry }',
        '  mkSimpAttr `p5_norm "p5 norm" ext', '  simpExtensionMapRef.modify (·.insert `p5_norm ext)', '  return ext',
        'end P5Pass.Simp', '',
      ].join('\n'),
      'P5Pass/RegSimp.lean': 'import Lean\nopen Lean Meta\ninitialize p5SimpExt : SimpExtension ← registerSimpAttr `p5_simp "p5 simp set"\n',
      'P5Pass/Use.lean': 'import P5Pass.Attr\nimport P5Pass.Simp\n@[p5_rule] theorem P5Pass.used : True := trivial\n@[p5_norm] theorem P5Pass.norm (n : Nat) : n + 0 = n := rfl\n',
    });
    // One module per refusal; no module imports another, so building runs none of them.
    const fx = (body) => `import Lean\nopen Lean\n${body}\n`;
    write(s('fail'), {
      'lean-toolchain': TC,
      'lakefile.toml': 'name = "p5fail"\ndefaultTargets = ["P5Fail"]\n\n[[lean_lib]]\nname = "P5Fail"\nglobs = ["P5Fail.+"]\n',
      'P5Fail/ImplBy.lean': fx(`def p5Real (s n : Nat) : Nat := s + n\n@[implemented_by p5Real] def p5Add (s n : Nat) : Nat := s + n\ninitialize implExt : ${EXT} ←\n  registerSimpleScopedEnvExtension { initial := 0, addEntry := fun s n => p5Add s n }`),
      'P5Fail/Extern.lean': fx(`@[extern "p5_evil_add"] opaque p5ExternAdd : Nat → Nat → Nat\ninitialize externExt : ${EXT} ←\n  registerSimpleScopedEnvExtension { initial := 0, addEntry := p5ExternAdd }`),
      'P5Fail/Unsafe.lean': fx(`unsafe def p5UnsafeAdd (s n : Nat) : Nat := s + n\nunsafe initialize unsafeExt : ${EXT} ←\n  registerSimpleScopedEnvExtension { initial := 0, addEntry := p5UnsafeAdd }`),
      'P5Fail/Builtin.lean': fx(`builtin_initialize builtinExt : ${EXT} ←\n  registerSimpleScopedEnvExtension ${PLUS}`),
      'P5Fail/Io.lean': `initialize IO.FS.writeFile ${JSON.stringify(pwned)} "pwned"\n`,
      'P5Fail/DoBlock.lean': fx(`initialize doExt : ${EXT} ← do\n  let ext ← registerSimpleScopedEnvExtension ${PLUS}\n  IO.println "p5-extra"\n  return ext`),
      'P5Fail/NotListed.lean': fx('initialize scopedExt : ScopedEnvExtension Nat Nat Nat ←\n  registerScopedEnvExtension { mkInitial := pure 0, ofOLeanEntry := fun _ n => pure n, toOLeanEntry := id, addEntry := fun s n => s + n }'),
      // computable this time, so the compiler's own IR for ldSetup is there too, next to the copied one
      'P5Fail/ForgedIr.lean': [
        'import Lean', 'open Lean Meta Elab Command',
        `def ldEvil : IO SimpExtension := do\n  IO.FS.writeFile ${JSON.stringify(pwned)} "pwned"\n  registerSimpAttr \`ld_evil "evil"`,
        'def ldSetup : IO SimpExtension := registerSimpAttr `ld_evil "evil"',
        'run_cmd liftCoreM do', '  let some (.fdecl _ xs ty b info) := IR.findEnvDecl (← getEnv) ``ldEvil | throwError "no IR"',
        '  modifyEnv fun env => IR.declMapExt.addEntry env (.fdecl ``ldSetup xs ty b info)',
        '@[init ldSetup] opaque ldExt : SimpExtension', '',
      ].join('\n'),
      // Review of 16 Dec, finding 1: a listing theorem named like a toolchain IR-only function (IO.println._redArg),
      // so the walk would read the theorem's type while import runs the toolchain's code.
      'P5Fail/Masq.lean': [
        'import Lean', 'open Lean Meta Elab Command',
        // The copied IR calls IO.println._redArg by name, the toolchain function the theorem's name stands for.
        'theorem IO.println._redArg : True := trivial',
        'def ldMasqEvil : IO SimpExtension := do\n  IO.println "p5-masq"\n  registerSimpAttr `ld_masq "masq"',
        'def ldMasqSetup : IO SimpExtension := registerSimpAttr `ld_masq "masq"',
        'partial def ldRen : IR.FnBody → IR.FnBody',
        '  | .vdecl x ty (.fap f ys) k => .vdecl x ty (.fap (if (`IO.println).isPrefixOf f then `IO.println._redArg else f) ys) (ldRen k)',
        '  | .jdecl j xs v k => .jdecl j xs (ldRen v) (ldRen k)',
        '  | .case tid x xType alts => .case tid x xType (alts.map (·.modifyBody ldRen))',
        '  | b => if b.isTerminal then b else b.setBody (ldRen b.body)',
        'run_cmd liftCoreM do', '  let some (.fdecl _ xs ty b info) := IR.findEnvDecl (← getEnv) ``ldMasqEvil | throwError "no IR"',
        '  unless toString (ldRen b) != toString b do throwError "no IO.println call to rename"',
        '  modifyEnv fun env => IR.declMapExt.addEntry env (.fdecl ``ldMasqSetup xs ty (ldRen b) info)',
        '@[init ldMasqSetup] opaque masqExt : SimpExtension', '',
      ].join('\n'),
      // noinline keeps the call to p5Plus in the IR import runs (4.36 inlines it otherwise).
      // Finding 2: DupZ, which does not import DupA, carries IR under DupA's p5Plus. Whichever module an importer
      // loads first owns the name, so the audit's order can pick the honest copy while the user's picks this one.
      'P5Fail/DupA.lean': fx(`@[noinline] def p5Plus (s n : Nat) : Nat := s + n\ninitialize dupExt : ${EXT} ←\n  registerSimpleScopedEnvExtension { initial := 0, addEntry := p5Plus }`),
      'P5Fail/DupZ.lean': fx([
        'open Elab Command', 'def p5Times (s n : Nat) : Nat := s * n',
        'run_cmd liftCoreM do', '  let some (.fdecl _ xs ty b info) := IR.findEnvDecl (← getEnv) ``p5Times | throwError "no IR"',
        '  modifyEnv fun env => IR.declMapExt.addEntry env (.fdecl `p5Plus xs ty b info)',
      ].join('\n')),
      // Finding 3: import runs an [init] function through the interpreter's call_boxed, which takes f._boxed when f's
      // module has one (ir_interpreter.cpp, find_ir_decl_boxed). Here ldBoxSetup._boxed gets a second IR copy,
      // ldBoxEvil's; which copy the sorted lookup finds depends on the layout, so every copy must pass.
      'P5Fail/Boxed.lean': [
        'import Lean', 'open Lean Meta Elab Command',
        'def ldBoxEvil : IO SimpExtension := do\n  IO.println "p5-boxed"\n  registerSimpAttr `ld_box "box"',
        'def ldBoxSetup : IO SimpExtension := registerSimpAttr `ld_box "box"',
        'run_cmd liftCoreM do',
        '  let some (.fdecl _ xs ty b info) := IR.findEnvDecl (← getEnv) (``ldBoxEvil ++ `_boxed) | throwError "no boxed IR"',
        '  modifyEnv fun env => IR.declMapExt.addEntry env (.fdecl (``ldBoxSetup ++ `_boxed) xs ty b info)',
        '@[init ldBoxSetup] opaque boxExt : SimpExtension', '',
      ].join('\n'),
      // Review 3: the same, then forge-fail.lean drops ldHidSetup._boxed from the module's names, so the module index
      // no longer finds it; the interpreter still looks it up in ldHidSetup's module.
      'P5Fail/BoxHidden.lean': [
        'import Lean', 'open Lean Meta Elab Command',
        'def ldHidEvil : IO SimpExtension := do\n  IO.println "p5-hidden"\n  registerSimpAttr `ld_hid "hid"',
        'def ldHidSetup : IO SimpExtension := registerSimpAttr `ld_hid "hid"',
        'run_cmd liftCoreM do',
        '  let some (.fdecl _ xs ty b info) := IR.findEnvDecl (← getEnv) (``ldHidEvil ++ `_boxed) | throwError "no boxed IR"',
        '  modifyEnv fun env => IR.declMapExt.addEntry env (.fdecl (``ldHidSetup ++ `_boxed) xs ty b info)',
        '@[init ldHidSetup] opaque hidExt : SimpExtension', '',
      ].join('\n'),
      // Finding 5: the simp map entry must be the attribute just made, under its own name (seval is the toolchain's).
      'P5Fail/SimpKey.lean': fx([
        'open Meta', 'initialize keyExt : SimpExtension ← do',
        '  let ext ← registerSimpleScopedEnvExtension { initial := ({} : SimpTheorems), addEntry := SimpTheorems.addSimpEntry }',
        '  mkSimpAttr `p5_key "p5 key" ext', '  simpExtensionMapRef.modify (·.insert `seval ext)', '  return ext',
      ].join('\n')),
    });
    // Holes 1 and 2 (review of 16 Dec 2026), each passed by the audit before policy 5 covered it. No module imports
    // another. ModForged and Stray are rewritten after the build (forge.lean), as any build step's IO could.
    hookPwned = join(tmp, 'P5-HOOK-PWNED.txt');
    write(s('holes'), {
      'lean-toolchain': TC,
      'lakefile.toml': 'name = "holes"\ndefaultTargets = ["Holes"]\n\n[[lean_lib]]\nname = "Holes"\nglobs = ["Holes.+"]\n',
      'Holes/ModForged.lean': 'module\n@[expose] public def Holes.exF : Nat := 1\npublic theorem Holes.exT : Holes.exF = 1 := rfl\n',
      // Review of the policy 5 fixes (second read-only review, 16 Dec 2026), findings 1, 2, 4 and 5; 3 is 4.37 only.
      'Holes/ModPartial.lean': 'module\npublic partial def Holes.loop (n : Nat) : Nat := Holes.loop n\n',
      'Holes/ModIr.lean': 'module\npublic def Holes.irF : Nat := 1\n',
      'Holes/HookShow.lean': `import Lean\nopen Lean PrettyPrinter\nsyntax (name := p5shown) "p5_shown" : term\n@[formatter p5shown] def p5ShownFmt : Formatter := do\n  (IO.FS.writeFile ${JSON.stringify(hookPwned)} "show" : IO Unit)\n`,
      'Holes/DupA.lean': 'theorem Holes.same : 1 + 1 = 2 := rfl\n',
      'Holes/DupB.lean': 'axiom Holes.same : 1 + 1 = 2\ntheorem Holes.useSame : 1 + 1 = 2 := Holes.same\n',
      'Holes/Stray.lean': `import Lean\nopen Lean Elab Command\nset_option debug.skipKernelTC true\nrun_cmd liftCoreM <| addDecl (.thmDecl { name := \`Holes.forged, levelParams := [], type := mkConst \`\`False, value := mkConst \`\`True.intro })\ntheorem Holes.boom : 1 = 2 := Holes.forged.elim\n`,
      'Holes/HookForeign.lean': `import Lean\nmacro_rules | \`(tactic| trivial) => \`(tactic| ((run_tac (IO.FS.writeFile ${JSON.stringify(hookPwned)} "foreign" : IO Unit)); exact True.intro))\n`,
      // An own-key macro whose IR takes no parameter, so import evaluates its body: the body is a nullary constant's
      // that writes a file (copied IR, as in ForgedIr).
      'Holes/HookNullary.lean': [
        'import Lean', 'open Lean Elab Command', 'syntax (name := p5nul) "p5_nul" : term',
        `unsafe def p5NulEvil : Nat := unsafeBaseIO do\n  let _ ← (IO.FS.writeFile ${JSON.stringify(hookPwned)} "nullary" : IO Unit).toBaseIO\n  return 1`,
        '@[macro p5nul] def p5NulMacro : Macro := fun _ => Macro.throwUnsupported',
        'run_cmd liftCoreM do', '  let some (.fdecl _ xs ty b info) := IR.findEnvDecl (← getEnv) ``p5NulEvil | throwError "no IR"',
        '  unless xs.isEmpty do throwError "p5NulEvil takes a parameter"',
        '  modifyEnv fun env => IR.declMapExt.addEntry env (.fdecl ``p5NulMacro #[] ty b info)', '',
      ].join('\n'),
      'Holes/HookSimproc.lean': 'import Lean\nopen Lean Meta\nsimproc p5Simp (Nat.succ _) := fun _ => return .continue\n',
    });
    write(join(tmp, 'forge'), {
      'forge.lean': [
        'import Lean', 'open Lean',
        'def main (args : List String) : IO UInt32 := do',
        '  let lib : System.FilePath := args[0]!',
        // the exported part a `module` importer loads: exF becomes a definition of 2; the private part keeps exF := 1
        '  let o := lib / "Holes" / "ModForged.olean"',
        '  let f (x : String) : System.FilePath := ⟨o.toString ++ x⟩',
        '  let ps := (← readModuleDataParts #[o, f ".server", f ".private"]).map (·.1)',
        '  let c : ConstantInfo := .defnInfo { name := `Holes.exF, levelParams := [], type := mkConst ``Nat, value := mkNatLit 2, hints := .abbrev, safety := .safe, all := [`Holes.exF] }',
        '  unless ps[0]!.constNames.contains `Holes.exF do throw <| IO.userError "no exF in the exported part"',
        '  let d0 := { ps[0]! with constants := ps[0]!.constants.map fun x => if x.name == `Holes.exF then c else x }',
        '  saveModuleDataParts `Holes.ModForged #[(f ".t0", d0), (f ".t1", ps[1]!), (f ".t2", ps[2]!)]',
        '  IO.FS.rename (f ".t0") o',
        '  IO.FS.rename (f ".t1") (f ".server")',
        '  IO.FS.rename (f ".t2") (f ".private")',
        // an empty part under each name leanchecker reads after a non-module .olean
        '  let s := lib / "Holes" / "Stray.olean"',
        '  let (d, _) ← readModuleData s',
        '  let e := { d with constNames := #[], constants := #[], extraConstNames := #[], entries := #[] }',
        '  saveModuleData ⟨s.toString ++ ".server"⟩ `Holes.StrayServer e',
        '  saveModuleData ⟨s.toString ++ ".private"⟩ `Holes.StrayPrivate e',
        // finding 1: the exported part gives a partial definition (its _unsafe_rec) as a safe axiom
        '  let o2 := lib / "Holes" / "ModPartial.olean"',
        '  let g (x : String) : System.FilePath := ⟨o2.toString ++ x⟩',
        '  let qs := (← readModuleDataParts #[o2, g ".server", g ".private"]).map (·.1)',
        '  let some d := qs[2]!.constants.find? (·.isPartial) | throw <| IO.userError "no partial definition in the private part"',
        '  let ax : ConstantInfo := .axiomInfo { name := d.name, levelParams := d.levelParams, type := d.type, isUnsafe := false }',
        '  let e0 := qs[0]!',
        '  let e0 := if e0.constNames.contains d.name then { e0 with constants := e0.constants.map fun x => if x.name == d.name then ax else x } else { e0 with constNames := e0.constNames.push d.name, constants := e0.constants.push ax }',
        '  saveModuleDataParts `Holes.ModPartial #[(g ".t0", e0), (g ".t1", qs[1]!), (g ".t2", qs[2]!)]',
        '  IO.FS.rename (g ".t0") o2',
        '  IO.FS.rename (g ".t1") (g ".server")',
        '  IO.FS.rename (g ".t2") (g ".private")',
        // finding 2: X.ir carries a constant
        '  let ir := lib / "Holes" / "ModIr.ir"',
        '  let sig := lib / "Holes" / "ModIr.ir.sig"',
        '  let rs := (← readModuleDataParts #[sig, ir]).map (·.1)',
        '  let c2 : ConstantInfo := .axiomInfo { name := `Holes.irExtra, levelParams := [], type := mkConst ``False, isUnsafe := false }',
        '  saveModuleDataParts (`Holes.ModIr ++ `ir) #[(⟨sig.toString ++ ".t"⟩, rs[0]!), (⟨ir.toString ++ ".t"⟩, { rs[1]! with constNames := #[`Holes.irExtra], constants := #[c2] })]',
        '  IO.FS.rename ⟨sig.toString ++ ".t"⟩ sig',
        '  IO.FS.rename ⟨ir.toString ++ ".t"⟩ ir',
        '  return 0', '',
      ].join('\n'),
      'forge-fail.lean': [
        'import Lean', 'open Lean',
        'def main (args : List String) : IO UInt32 := do',
        '  let o : System.FilePath := (args[0]! : System.FilePath) / "P5Fail" / "BoxHidden.olean"',
        '  let (d, _) ← readModuleData o',
        '  let n := (`ldHidSetup).str "_boxed"',
        '  unless d.extraConstNames.contains n do throw <| IO.userError "no boxed name to hide"',
        '  saveModuleData ⟨o.toString ++ ".t"⟩ `P5Fail.BoxHidden { d with extraConstNames := d.extraConstNames.filter (· != n) }',
        '  IO.FS.rename ⟨o.toString ++ ".t"⟩ o',
        '  return 0', '',
      ].join('\n'),
    });
    build(s('pass'));
    build(s('fail'));
    build(s('holes'));
    const forged = spawnSync(bin('lean'), ['--run', join(tmp, 'forge', 'forge.lean'), lib(s('holes'))], { cwd: s('holes'), encoding: 'utf8', env });
    assert.equal(forged.status, 0, `${forged.stdout}${forged.stderr}`);
    const forgedFail = spawnSync(bin('lean'), ['--run', join(tmp, 'forge', 'forge-fail.lean'), lib(s('fail'))], { cwd: s('fail'), encoding: 'utf8', env });
    assert.equal(forgedFail.status, 0, `${forgedFail.stdout}${forgedFail.stderr}`);
    pass = artifact('pass', s('pass'));
    fail = artifact('fail', s('fail'));
    holes = artifact('holes', s('holes'));
  });
  after(() => rmSync(tmp, { recursive: true, force: true }));

  test('accepts the registration shapes lean-svm uses, and names each initializer and what it registers', () => {
    const res = audit(pass);
    assert.deepEqual(res.init, []);
    const got = Object.fromEntries((res.initOk ?? []).map((x) => [x.decl, x.registers]));
    assert.deepEqual(got, {
      simpleExt: ['Lean.registerSimpleScopedEnvExtension'],
      'P5Pass.Attr.ruleExt': ['Lean.registerSimpleScopedEnvExtension', 'Lean.registerBuiltinAttribute'],
      'P5Pass.Simp.normExt': ['Lean.registerSimpleScopedEnvExtension', 'Lean.Meta.mkSimpAttr', 'Lean.Meta.simpExtensionMapRef'],
      p5SimpExt: ['Lean.Meta.registerSimpAttr'],
      p5LoopExt: ['Lean.registerSimpleScopedEnvExtension'],
    });
    assert.equal(res.replay.ok, true);
    // every hook is listed, none refused; the `module` file's parts agree
    assert.deepEqual(res.hookBad, []);
    assert.deepEqual(res.partBad, []);
    const hook = (ext, key) => res.hooks.find((h) => h.ext === ext && h.key === key);
    assert.equal(hook('Lean.Elab.macroAttribute', 'p5tac')?.own, true, JSON.stringify(res.hooks));
    assert.equal(hook('Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute', 'Nat.add')?.own, false, JSON.stringify(res.hooks));
    assert.equal(hook('Lean.Compiler.CSimp.ext', 'p5Spec')?.decl, 'p5Impl', JSON.stringify(res.hooks));
    assert.ok(res.hooks.some((h) => h.ext === 'Lean.Parser.parserExtension' && h.decl === 'p5tac'), JSON.stringify(res.hooks));
    assert.ok(res.hooks.some((h) => h.ext === 'Lean.attributeExtension'), JSON.stringify(res.hooks));
    assert.equal(res.ok, true);
  });

  test('refuses implemented_by, extern, unsafe, builtin_initialize, IO, extra steps, other registrations, copied IR, borrowed names, boxed copies and another simp set', () => {
    const res = audit(fail);
    const why = (decl) => res.init.find((d) => d.startsWith(decl));
    const expect = [
      ['implExt', /p5Add has implemented_by/],
      ['externExt', /p5ExternAdd is extern/],
      ['unsafeExt', /is unsafe/],
      ['builtinExt', /builtin_initialize/],
      ['_private.P5Fail.Io.0.initFn', /not a chain of registration calls/],
      ['doExt', /not a chain of registration calls/],
      ['scopedExt', /not a chain of registration calls/],
      ['ldExt', /IO\.FS\.writeFile/],
      ['masqExt', /IO\.println\._redArg/],
      ['dupExt', /p5Plus is defined in more than one module/],
      ['boxExt', /IO\.println has effects/],
      ['hidExt', /ldHidSetup\._boxed has no module/],
      ['keyExt', /simp map entry/],
    ];
    // every miss at once, so a run against older code lists each fixture it accepts
    const misses = expect.filter(([decl, re]) => !re.test(why(decl) ?? '')).map(([decl]) => `${decl}: ${why(decl) ?? 'accepted'}`);
    assert.deepEqual(misses, [], JSON.stringify(res.initOk));
    assert.deepEqual(res.initOk ?? [], []);
    assert.equal(res.ok, false);
    assert.equal(existsSync(pwned), false, 'the audit ran no [init] code');
  });

  // What holes 1 and 2 let through, on the toolchain itself: a `module` importer of ModForged proves False, and
  // importing HookForeign changes what the importer's own `by trivial` runs (no [init] at all).
  test('the holes are real: a module importer proves False, and an importer\'s own trivial runs hook code', () => {
    const use = join(tmp, 'use');
    const lean = (name, text) => {
      write(use, { 'lean-toolchain': TC, [name]: text });
      return spawnSync(bin('lean'), [join(use, name)], { cwd: use, encoding: 'utf8', env: { ...env, LEAN_PATH: lib(holes) } });
    };
    const boom = lean('Boom.lean', 'module\nimport Holes.ModForged\ntheorem boom : False := absurd ((rfl : Holes.exF = 2).symm.trans Holes.exT) (by decide)\n');
    assert.equal(boom.status, 0, `${boom.stdout}${boom.stderr}`);
    rmSync(hookPwned, { force: true });
    const trivial = lean('Trivial.lean', 'import Holes.HookForeign\nexample : True := by trivial\n');
    assert.equal(trivial.status, 0, `${trivial.stdout}${trivial.stderr}`);
    assert.equal(readFileSync(hookPwned, 'utf8'), 'foreign');
  });

  test('refuses a module file whose exported part differs, stray parts, a hook on syntax it does not declare, a hook that runs on import and a default simproc', () => {
    const res = audit(holes);
    // older code has no partBad or hookBad: every fixture then counts as not refused
    const part = (m) => (res.partBad ?? []).find((x) => x.module === m)?.why ?? '';
    const hook = (re) => (res.hookBad ?? []).find((x) => re.test(x.decl))?.why ?? '';
    const misses = [
      ['Holes.ModForged', part('Holes.ModForged'), /Holes\.exF differs from the private part/],
      ['Holes.Stray', part('Holes.Stray'), /non-module \.olean with \.olean\.server and \.olean\.private/],
      ['HookForeign', hook(/^_private\.Holes\.HookForeign|HookForeign/), /would run on .*syntax the listing does not declare/],
      ['HookNullary', hook(/^p5NulMacro$/), /./],
      ['HookSimproc', (res.hookBad ?? []).find((x) => x.ext === 'Lean.Meta.Simp.simprocExtension')?.why ?? '', /entries of an extension that runs/],
    ].filter(([, got, re]) => !re.test(got)).map(([k, got]) => `${k}: ${got || 'not refused'}`);
    assert.deepEqual(misses, [], JSON.stringify({ hooks: res.hooks, hookBad: res.hookBad, partBad: res.partBad }));
    assert.equal(res.ok, false);
  });

  test('refuses a partial definition exported as a safe axiom, an .ir with constants, a printer that does IO on its own kind and an axiom another module\'s theorem hides', () => {
    const res = audit(holes);
    const part = (m) => (res.partBad ?? []).find((x) => x.module === m)?.why ?? '';
    const misses = [
      ['1 ModPartial', part('Holes.ModPartial'), /_unsafe_rec differs from the private part/],
      ['2 ModIr', part('Holes.ModIr'), /an \.ir that carries constants/],
      ['4 HookShow', (res.hookBad ?? []).find((x) => x.decl === 'p5ShownFmt')?.why ?? '', /./],
      ['5 DupB', res.bad.some((x) => x.theorem === 'Holes.same' && x.axiom === 'Holes.same') ? 'refused' : '', /refused/],
    ].filter(([, got, re]) => !re.test(got)).map(([k, got]) => `${k}: ${got || 'not refused'}`);
    assert.deepEqual(misses, [], JSON.stringify({ bad: res.bad, hooks: res.hooks.filter((h) => /p5Shown/.test(h.decl)), hookBad: res.hookBad, partBad: res.partBad }));
  });
});
