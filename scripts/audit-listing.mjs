// Kernel audit of a built Lean repository: every declaration in every module the listing imports (theorems, defs,
// opaques, axioms, private ones; dependencies included) must rest on propext, Quot.sound and Classical.choice only
// (no sorryAx, no custom axiom, no native_decide); only the listing's own theorems are counted. The Lean toolchain and
// TRUSTED_DEPS packages whose rev and .olean digest match a pin are exempt and named in the result.
// Then the toolchain's leanchecker replays every module of the listing and of every untrusted package, so a proof that
// skipped the kernel (set_option debug.skipKernelTC) fails even though its axioms look clean. [init] code is refused
// unless it only registers an extension (policy 5, below). Every name in the program's output is hex-encoded, every
// marker is counted in the closing LDAUDIT line, and a marker that does not parse or a count that does not match fails.
//
// Threat model for [init]. The audit never runs listing code: the program imports with importModules (loadExts :=
// false) and initializers off, and leanchecker replays without extensions. [init] is refused for the people who import
// the listing: in their editor or build, [init] code and the extension functions it registers (addEntryFn,
// addImportedFn and the like) run as compiled code, and compiled code can differ from the kernel value the audit reads,
// through implemented_by, extern, export, unsafe, or IR the source did not produce.
// Policy 5 accepts an [init] only when all of these hold, and refuses it otherwise (LDINIT, with the reason):
//  1. it is a regular [init] entry of a checked module, never builtin_initialize, and not an entry found only in the IR;
//  2. its kernel value is IO binds of calls to ldRegs (exact names, toolchain functions) ending in `return ext`, or one
//     such call; ST.Ref.modify counts only as `simpExtensionMapRef.modify (·.insert name ext)`, the third step of
//     registerSimpAttr written out by hand, after `mkSimpAttr name _ ext` with that ext from the chain. The four, each needed by lean-svm b271b4c or its closest sibling:
//     registerSimpleScopedEnvExtension (all four lean-svm initializers; its Descr holds pure closures only),
//     registerBuiltinAttribute (three of them; add and erase run when someone applies the attribute, like a tactic
//     runs when someone calls it, so they are left out of 3 and 4), mkSimpAttr (UInt64ArithAuto: a simp attribute whose
//     add and erase are the toolchain's), registerSimpAttr (the toolchain's own composition of those three steps, which
//     register_simp_attr expands to). Not registerScopedEnvExtension, registerSimprocAttr or registerLabelAttr: their
//     mkInitial and ofOLeanEntry run IO or evaluate declarations on import.
//  3. every constant of a checked module reached from that value (addEntry, initial and the rest, not add or erase) has
//     no implemented_by, extern or export, is not unsafe, partial, noncomputable or itself [init]; the axiom check
//     covers every declaration of a checked module already;
//  4. the IR import runs agrees: every IR copy of the initializer and of each checked function it reaches (every copy
//     the interpreter could pick, its _boxed variant too) is named after a declaration of its own module, by a name
//     no other loaded module carries, and is a plain function that applies no closure it did not make, calls registration
//     functions, checked code walked the same way, or toolchain functions that are safe (or a safe one's
//     implementation, or one of the compiler's borrowed array reads, taken as the safe read it copies) with no IO,
//     ST or Environment in their types, through definitions and constructor fields; a
//     toolchain specialization must be of such a function on instances only, or made inside one. add and erase
//     closures, and closed terms only they capture, are not walked only when they go straight into the AttributeImpl
//     given to registerBuiltinAttribute.
// Accepted ones print LDINITOK with the registration functions, counted in LDAUDIT like every marker. Known limits:
// the walk checks what IR calls, not data shapes, so forged IR can type-confuse, read or write objects it holds (the
// simp map's contents included, under any name) and hand closures it finds there to pure toolchain functions that apply
// them; toolchain externs with pure types still print or sleep (dbgTrace); the first-order test reads binder types as
// written; a precompiled module's native initializer evaluates its closed terms on load; untrusted-package modules
// nothing in the listing imports are replayed but not scanned.
//
// Module parts (policy 5, review of 16 Dec 2026). A `module` file builds to X.olean (the exported part), X.olean.server
// and X.olean.private, plus X.ir (and X.ir.sig from 4.33), on every toolchain from 4.29.1 to 4.37.0. An importer that is
// itself a `module` loads X.olean as its kernel environment and extension entries (X.olean.private under `import all`);
// any other importer, importModules at its default level (this audit) and leanchecker load X.olean.private; the editor
// reads X.olean.server's entries; the interpreter runs X.ir's IR, or X.olean's when X.ir is not loaded. leanchecker
// replays the last part it finds, whatever the module is. So for every checked module (LDPART, with the reason):
//  - each part's constNames name its constants, in order;
//  - a non-module .olean has no .olean.server or .olean.private beside it, which leanchecker would replay in its place;
//  - in a `module` file, every constant of the exported and server parts agrees with the private part's constant of that
//    name: identical, or what the toolchain itself exports (addDecl): a theorem, definition or opaque as an axiom with
//    the same name, universe parameters and type, unsafe if the private one is unsafe or partial. The private part is the one this program scans
//    and leanchecker replays, so every type an importer can use was kernel-checked and every value it can unfold is that
//    value; the exported and server parts' IR names, [init] entries, IR and hook entries (below) must be the private
//    part's or X.ir's, so the checks here cover what a `module` importer runs;
//  - X.ir, which an importer that loads none of a module's .olean parts (`meta import`, the editor) takes as the
//    module's data, carries no constants and only IR, [init] and package entries, and exists only for a `module` file.
// X.ir.sig is read only by leanir when it compiles an importer's code, not on import; it is outside the audit.
//
// Hooks (policy 5, review of 16 Dec 2026). Without any [init], an importer's toolchain evaluates declarations named in
// some extensions' entries on import (evalConst in addImportedFn or ofOLeanEntry) and runs them inside the importer's own
// elaboration, editor or compiled code. HOOK_KEYED, HOOK_PARSER, HOOK_CSIMP, HOOK_ATTR and HOOK_REFUSED are every such
// extension of 4.29.1 to 4.37.0, read from each release's evalConst and evalConstCheck call sites plus csimp (a
// compiled call to one constant runs another); a newer toolchain is refused (MAX_TOOLCHAIN) until its sites are read.
// Every tagged declaration of a checked module is listed (LDHOOK: extension, declaration, key, own), and refused with the
// reason (LDHOOKBAD) unless:
//  - keyed attributes (macro, term_elab, command_elab, tactic, delab, app_unexpander, formatter, parenthesizer, the do,
//    grind, sym and try? elaborators): import evaluates the declaration. A printing attribute (delab, app_unexpander,
//    formatter, parenthesizer; `notation` makes unexpanders for toolchain constants) must pass conditions 3 and 4 whole,
//    whatever its key, since one printer's output can carry any kind to the next. For an elaborating one, when the key
//    is the listing's own (a syntax kind or constant of a checked module, not a builtin kind), the value runs only on
//    that syntax, like a function the importer calls: it is listed, and must be a closure (every IR copy takes a
//    parameter) or else pass conditions 3 and 4 for what import evaluates; when the key is anyone else's (macro_rules
//    for the toolchain's `trivial`), the value runs on the importer's own code and is refused;
//  - parser entries and every constant of type ParserDescr or TrailingParserDescr (the printer evaluates one named as
//    a kind): the constant must pass conditions 3 and 4; a ParserDescr naming a raw parser by `ParserDescr.parser`
//    must name a toolchain one;
//  - csimp: when the replaced constant is the listing's own, only calls to it change, listed; else the replacement
//    must pass conditions 3 and 4;
//  - attribute builders (declare_syntax_cat): toolchain code, listed;
//  - everything in HOOK_REFUSED (default simprocs, which run inside every simp; cbv simprocs, VCGen frame procs, compiler
//    passes and constant folders, linter handlers, code actions, widgets, RPC methods, docstring extensions, env linters,
//    try? and library suggestion generators, deferred doc checks, combinator formatters and parenthesizers, replacement
//    macros for deprecated syntax) is refused.
// Known limits: a listing's own syntax can be written to match text an importer meant for other syntax (a high-priority
// token for "("), and its own elaborators then run there; they are listed in the receipt, not proved pure. Use, not
// import: an auto-param (`(h : p := by tac)`) evaluates a listing constant of type Syntax when an importer's call
// leaves the argument out, and #eval, native_decide and evalExpr run what the importer asks for; neither is a hook.
// Accepted by decision (Kay, 18 Dec 2026: "policy 5 should accept them both"): the 8 hooks policy 5 refused in lean-svm
// b271b4c and percolator-lean d272de1, lean-svm's two raw tactic parsers (`svm_tx_step … dirty …` in
// LeanSVM.Verify.TxForward, `svm_constructive_tx … dirty …` in LeanSVM.Verify.ConstructiveAuto, built from
// `Parser.withForbidden "dirty" Parser.termParser`) and the combinator formatter and parenthesizer entry the toolchain
// generates in each of those two modules. HOOKS_ACCEPTED names each one by module, extension, declaration, key and
// refusal reason, and only for a run whose subject is one of those two repositories at that full commit (REPO, REF and
// COMMIT all equal, subdir empty). They are accepted all or nothing: exactly those 8, each once, else every one stays
// refused. Any other refusal, the same names in another module or under another key, another reason (a second
// combinator entry makes it "2 entries") or another repository, ref or commit stays refused. The receipt and the
// kernel-checks record list them under hookAccepted: still listed hooks (LDHOOK), accepted by decision, not proved pure.
// Known limits: a combinator entry is matched by its count, not by the declaration it names; the per-module fallback
// run merges identical lines, so a second identical registration there is not seen. No AUDIT_POLICY bump: the checks
// are the same for every other subject, and no record exists for these two commits.
// Usage: node scripts/audit-listing.mjs <builtRepoDir> [--out receipt.json]   |   ... target [base.json head.json]
// The repo must already be built. This feeds one .lean source to the toolchain's lean on stdin, then runs leanchecker.
import { spawnSync } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { existsSync, mkdtempSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { delimiter, isAbsolute, join, relative, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { kernelReplay } from '../packages/prove/src/check-stage.mjs';

export const ALLOWED = ['propext', 'Quot.sound', 'Classical.choice'];

// The declaration policy's version, shared by listings and core libraries. Bump it when the checks change: records
// made under an older version are flagged for re-audit. 1 was the audit before 9 Dec 2026; 2 audits the whole import
// closure without running initializers; 3 (11 Dec 2026) hex-encodes names and counts markers, replays every module of
// untrusted packages, refuses all [init] code and trusts a package only by a pinned .olean digest.
// 4 (11 Dec 2026) refuses a checked module that declares an allowed axiom's name itself, and toolchains older than
// MIN_TOOLCHAIN.
// 5 (16 Dec 2026) accepts an [init] that only registers an extension (header), names it in LDINITOK, and says why
// each refused one is refused; checks a `module` file's exported and server parts against its private part (LDPART);
// lists every import-time hook (LDHOOK) and refuses the unsound ones (LDHOOKBAD); refuses toolchains newer than
// MAX_TOOLCHAIN. A record made under 4 had no [init], but was never checked for parts or hooks: re-audit it.
export const AUDIT_POLICY = 5;

// The oldest Lean release the audit accepts. The listing picks the lean and leanchecker that check it, so an old release
// with a kernel bug fixed since must not be one. 4.29.1 is the oldest any listing pins (registry/ecosystem.json, 11 Dec
// 2026); raise it when a kernel soundness fix ships.
export const MIN_TOOLCHAIN = [4, 29, 1];
// The newest release whose hook extensions (header) were read: a newer one can add an extension that runs declarations
// on import, so it is refused until its evalConst call sites are read and HOOK_* updated.
export const MAX_TOOLCHAIN = [4, 37, 0];

/** Why a toolchain is refused, or null: it must be a leanprover/lean4:vX.Y.Z release (or -rcN, which sorts before
 *  X.Y.Z) from MIN_TOOLCHAIN to MAX_TOOLCHAIN. verify-listing.yml, receipts, records and bounties all go through this. */
export function toolchainError(tc) {
  const m = String(tc ?? '').match(/^leanprover\/lean4:v(\d+)\.(\d+)\.(\d+)(-rc\d+)?$/);
  if (!m) return `toolchain must be a leanprover/lean4:vX.Y.Z release, got ${JSON.stringify(tc ?? null)}`;
  const cmp = (w) => m.slice(1, 4).map((x, i) => Number(x) - w[i]).find((x) => x !== 0) ?? 0;
  if ((cmp(MIN_TOOLCHAIN) || (m[4] ? -1 : 0)) < 0) return `toolchain ${tc} is older than leanprover/lean4:v${MIN_TOOLCHAIN.join('.')}, the oldest the audit accepts`;
  return cmp(MAX_TOOLCHAIN) > 0 ? `toolchain ${tc} is newer than leanprover/lean4:v${MAX_TOOLCHAIN.join('.')}, the newest whose hook extensions the audit has read` : null;
}

// Hook extensions (header), by the name each registers under, from the evalConst and evalConstCheck call sites of every
// leanprover/lean4 release from 4.29.1 to 4.37.0 (a name absent from one release is harmless there).
// Keyed attributes whose declarations only print terms or syntax (the importer's hovers and messages):
export const HOOK_SHOW = ['Lean.PrettyPrinter.Delaborator.delabAttribute', 'Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute',
  'Lean.PrettyPrinter.formatterAttribute', 'Lean.PrettyPrinter.parenthesizerAttribute', 'Lean.PrettyPrinter.categoryParenthesizerAttribute'];
// Keyed attributes whose declarations elaborate, or expand into syntax that is elaborated:
export const HOOK_KEYED = ['Lean.Elab.macroAttribute', 'Lean.Elab.Term.termElabAttribute', 'Lean.Elab.Command.commandElabAttribute',
  'Lean.Elab.Tactic.tacticElabAttribute', 'Lean.Elab.Do.doElemElabAttribute', 'Lean.Elab.Do.controlInfoElemAttribute',
  'Lean.Elab.Command.inductiveElabAttr', 'Lean.Elab.Term.Quotation.precheckAttribute', 'Lean.Elab.Tactic.Grind.grindTacElabAttribute',
  'Lean.Elab.Tactic.Grind.symSimprocElabAttribute', 'Lean.Elab.Tactic.Grind.symDSimprocElabAttribute',
  'Lean.Elab.Tactic.Grind.symDischargerElabAttribute', 'Lean.Elab.Tactic.Try.tryTacticElabAttribute'];
// Extensions whose declarations run in the importer with no syntax of the listing's own to opt in (default simprocs run
// in every simp), or outside Lean code (widgets): any entry in a checked module is refused.
export const HOOK_REFUSED = ['Lean.Meta.Simp.simprocExtension', 'Lean.Meta.Simp.simprocSEvalExtension',
  'Lean.Elab.Tactic.BVDecide.Frontend.bvNormalizeSimprocExt', 'Lean.Meta.Tactic.BVDecide.bvNormalizeSimprocExt', 'cbvSimprocExt',
  'Lean.Elab.Tactic.Do.Internal.VCGen.frameProcExt', 'Lean.Elab.Tactic.VCGen.frameProcExt', 'Lean.Compiler.LCNF.passManagerExt',
  'Lean.Compiler.LCNF.Simp.ConstantFold.folderExt', 'Lean.Linter.MissingDocs.missingDocsExt', 'Lean.Linter.unusedVariablesIgnoreFnsExt',
  'Lean.Linter.EnvLinter.envLinterExt', 'Lean.Linter.CodeQuality.packageCheckExt', 'Lean.CodeAction.holeCodeActionExt',
  'Lean.CodeAction.cmdCodeActionExt', 'Lean.Server.codeActionProviderExt', 'Lean.Server.userRpcProcedures',
  '_private.Lean.Widget.UserWidget.0.Lean.Widget.moduleRegistry', '_private.Lean.Widget.UserWidget.0.Lean.Widget.panelWidgetsExt',
  'Lean.Doc.docRoleExt', 'Lean.Doc.docCodeBlockExt', 'Lean.Doc.docDirectiveExt', 'Lean.Doc.docCommandExt', 'Lean.Doc.codeSuggestionExt',
  'Lean.Doc.codeBlockSuggestionExt', 'Lean.Doc.docInlineMdExt', 'Lean.Doc.docBlockMdExt', 'Lean.Doc.DeferredCheck.handlerExt',
  'Lean.Elab.Tactic.Try.trySuggestionExtension', 'Lean.LibrarySuggestions.librarySuggestionsExt',
  'Lean.PrettyPrinter.mkCombinatorFormatterAttribute', 'Lean.PrettyPrinter.mkCombinatorParenthesizerAttribute',
  'Lean.Elab.deprecatedSyntaxReplacementExt'];

// Hooks accepted by decision (header): exact LDHOOKBAD entries, each with its module, for these subjects only.
const rawParserHooks = (m, parsers) => [
  ...parsers.map((p) => ({ module: m, ext: 'Lean.Parser.parserExtension', decl: `${m}.${p}`, key: 'tactic', why: `${m}.${p} names a parser by an expression` })),
  ...['Lean.PrettyPrinter.mkCombinatorFormatterAttribute', 'Lean.PrettyPrinter.mkCombinatorParenthesizerAttribute'].map((x) => ({ module: m, ext: x, decl: x, key: x, why: '1 entries of an extension that runs the declarations they name in the importer' })),
];
export const HOOKS_ACCEPTED = {
  accepted: 'Kay, 18 Dec 2026: lean-svm\'s raw tactic parsers, a listed hook accepted by decision, not proved pure',
  subjects: [{ repo: 'aeyakovenko/lean-svm', commit: 'b271b4cd9c4e62fa1c414496928742a26bd81976' }, { repo: 'aeyakovenko/percolator-lean', commit: 'd272de1eea2fc87ce8c232e624ba2d0e67f7a2b2' }],
  hooks: [...rawParserHooks('LeanSVM.Verify.TxForward', ['tacticSvm_tx_step_Dirty_', '«tacticSvm_tx_step_Dirty_Using[_,,]»']),
    ...rawParserHooks('LeanSVM.Verify.ConstructiveAuto', ['tacticSvm_constructive_tx_Dirty_', '«tacticSvm_constructive_tx_Dirty_Using[_,,]»'])],
};

/** Whether a refused hook ({ module, ext, decl, key, why }) is one HOOKS_ACCEPTED names, in a run of one of its subjects. */
export function hookAcceptedFor(subject, h) {
  const pinned = HOOKS_ACCEPTED.subjects.some((s) => subject?.repo === s.repo && subject.ref === s.commit && subject.commit === s.commit && subject.subdir === '');
  return pinned && HOOKS_ACCEPTED.hooks.some((a) => a.module === h.module && a.ext === h.ext && a.decl === h.decl && a.key === h.key && a.why === h.why);
}

// Packages trusted as built, so not replayed: { name: { url, pins: { '<40-hex rev>': '<oleanDigest of its lib folder>' } } }.
// The .olean files come from the build job, where the listing's lakefile ran, so a manifest rev proves nothing about
// them: a package is trusted only when its manifest names this url and a pinned rev AND its files hash to that rev's
// digest, taken from a build of that rev alone. Empty until such digests are recorded: every package is replayed.
export const TRUSTED_DEPS = {};

// A module name the program, leanchecker and the receipt all read the same way. Anything else is refused.
const PLAIN = /^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$/;

/** Every .olean under `base`: { module, path }, module from the path ('' parts and odd names fail PLAIN later). */
export function oleanModules(base) {
  const out = [];
  const walk = (dir) => {
    if (!existsSync(dir)) return;
    for (const name of readdirSync(dir).sort()) {
      const p = join(dir, name);
      if (statSync(p).isDirectory()) walk(p);
      else if (name.endsWith('.olean')) out.push({ module: relative(base, p).replace(/\\/g, '/').replace(/\.olean$/, '').split('/').join('.'), path: p });
    }
  };
  walk(base);
  return out;
}

/** Module names for every .olean under <repo>/.lake/build/lib/lean (what this package built, not its deps). */
export const builtModules = (repo) => oleanModules(join(repo, '.lake', 'build', 'lib', 'lean')).map((x) => x.module);

/** sha256 over every file under `dir`, by relative path, for TRUSTED_DEPS pins. */
export function oleanDigest(dir) {
  const lines = [];
  const walk = (d) => {
    for (const name of readdirSync(d).sort()) {
      const p = join(d, name);
      if (statSync(p).isDirectory()) walk(p);
      else lines.push(`${relative(dir, p).replace(/\\/g, '/')} ${sha256(readFileSync(p))}`);
    }
  };
  walk(dir);
  return sha256(lines.join('\n'));
}

const NONCE = /^[0-9a-f]{32}$/;

/** The audit's Lean program, run with `lean --stdin --run`. It imports only Lean itself; the listing's modules load
 *  inside main through importModules (loadExts := false), which runs no [init] code and loads no extension state, the
 *  oleans' own precomputed axiom tables included. `roots` are the olean folders, searched after the toolchain's own.
 *  Every marker line carries `nonce`, which only this process knows, and prints names and paths hex-encoded (UTF-8),
 *  so no name can split or hide a line; LDAUDIT closes the run with the count of every other marker. */
export function auditSource(nonce, mods, counted = mods, roots = [], untrusted = roots) {
  if (!NONCE.test(nonce)) throw new Error('auditSource needs a 32-hex nonce');
  for (const m of [...mods, ...counted]) if (!PLAIN.test(m)) throw new Error(`auditSource: module name ${JSON.stringify(m)} is not plain`);
  return [
    'import Lean',
    'open Lean',
    `def ldAllowed : List Name := [${ALLOWED.map((a) => `\`\`${a}`).join(', ')}]`,
    'def ldHex (s : String) : String := s.toUTF8.foldl (fun acc b => acc ++ hexDigitRepr (b.toNat / 16) ++ hexDigitRepr (b.toNat % 16)) ""',
    'def ldN (n : Name) : String := ldHex n.toString',
    `def ldMods : List Name := [${counted.map((m) => `\`${m}`).join(', ')}]`,
    `def ldImports : Array Import := #[${mods.map((m) => `{ module := \`${m} }`).join(', ')}]`,
    `def ldRoots : List System.FilePath := [${roots.map((r) => JSON.stringify(r)).join(', ')}]`,
    `def ldUntrusted : List System.FilePath := [${untrusted.map((r) => JSON.stringify(r)).join(', ')}]`,
    // The axioms under a constant, from the declarations' own types and values, with one cache for the whole run.
    'partial def ldAxioms (env : Environment) (c : Name) : StateM (NameMap NameSet) NameSet := do',
    '  if let some s := (← get).find? c then return s',
    '  modify (·.insert c {})',
    '  let some ci := env.find? c | return {}',
    '  let mut s : NameSet := if ci matches .axiomInfo _ then ({} : NameSet).insert c else {}',
    '  let mut used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]',
    '  if let .inductInfo v := ci then used := used ++ v.ctors.toArray',
    '  for d in used do',
    '    for a in ← ldAxioms env d do s := s.insert a',
    '  modify (·.insert c s)',
    '  return s',
    // A named theorem's axioms as one census token: hex names joined by ",", sorted later, "-" for none.
    'def ldJoin (s : NameSet) : String := match s.toList.map ldN with | [] => "-" | l => ",".intercalate l',
    // Policy 5 (header). Condition 2: the allowed calls, matched by exact name and arity, and the arguments they
    // evaluate on import (an AttributeImpl's core only). The modify step reports the map it adds to.
    'def ldRegs : List Name := [`Lean.registerSimpleScopedEnvExtension, `Lean.registerBuiltinAttribute, `Lean.Meta.mkSimpAttr, `Lean.Meta.registerSimpAttr]',
    'def ldMarks : List Name := [`IO.RealWorld, `ST, `EST, `Lean.Environment, `Lean.Kernel.Environment]',
    'def ldIsReg (f r : Name) : Bool := f == r || f == r ++ `_redArg || f == r ++ `_boxed',
    'def ldCall (e : Expr) : Option (Name × Array Expr) :=',
    '  let as := e.getAppArgs',
    '  match e.getAppFn with',
    '  | .const f _ =>',
    '    if f == `Lean.registerSimpleScopedEnvExtension && as.size == 3 then some (f, as)',
    '    else if f == `Lean.registerBuiltinAttribute && as.size == 1 && as[0]!.isAppOfArity `Lean.AttributeImpl.mk 3 then some (f, #[as[0]!.getAppArgs[0]!])',
    '    else if f == `Lean.Meta.mkSimpAttr && as.size == 4 then some (f, as)',
    '    else if f == `Lean.Meta.registerSimpAttr && as.size == 3 then some (f, as)',
    '    else if f == `ST.Ref.modify && as.size == 6 && as[4]!.isConstOf `Lean.Meta.simpExtensionMapRef && (match as[5]! with | .lam _ _ b _ => b.isAppOfArity `Std.HashMap.insert 7 && b.getAppArgs[4]! == .bvar 0 | _ => false) then some (`Lean.Meta.simpExtensionMapRef, as)',
    '    else none',
    '  | _ => none',
    // Each step: the call, its arguments, and the free variable its result is bound to; then the monad instances.
    'partial def ldChain (e : Expr) (k : Nat := 0) : Option (Array (Name × Array Expr × Expr) × Array Expr) :=',
    '  let as := e.getAppArgs',
    '  let x := mkFVar ⟨.num `ldStep k⟩',
    '  if e.isAppOfArity `Bind.bind 6 && as[0]!.isConstOf `IO then',
    '    match as[5]!, ldCall as[4]! with',
    '    | .lam _ _ b _, some (f, xs) => (ldChain (b.instantiate1 x) (k + 1)).map fun (ss, is) => (#[(f, xs, x)] ++ ss, #[as[1]!] ++ is)',
    '    | _, _ => none',
    '  else if e.isAppOfArity `Pure.pure 4 && as[0]!.isConstOf `IO && as[3]!.isFVar then some (#[], #[as[1]!])',
    '  else (ldCall e).map fun (f, xs) => (#[(f, xs, x)], #[])',
    // mkSimpAttr gets an extension registered earlier in the chain, and the simp map entry is that attribute's own
    // name and extension, so it adds a set and never replaces another (review of 16 Dec, finding 5).
    'def ldLinked (ss : Array (Name × Array Expr × Expr)) : Bool := Id.run do',
    '  for i in [0:ss.size] do',
    '    let (f, xs, _) := ss[i]!',
    '    let before := ss.extract 0 i',
    '    if f == `Lean.Meta.mkSimpAttr then',
    '      unless before.any (fun (g, _, x) => g == `Lean.registerSimpleScopedEnvExtension && xs[2]! == x) do return false',
    '    if f == `Lean.Meta.simpExtensionMapRef then',
    '      let ok := match xs[5]! with',
    '        | .lam _ _ b _ => before.any fun (g, zs, _) => g == `Lean.Meta.mkSimpAttr && zs[0]! == b.getAppArgs[5]! && zs[2]! == b.getAppArgs[6]!',
    '        | _ => false',
    '      unless ok do return false',
    '  return true',
    // Condition 3, on the constants of checked modules reached from those arguments.
    'def ldIsInit (env : Environment) (c : Name) : Bool :=',
    '  match env.getModuleIdxFor? c with',
    '  | some i => (regularInitAttr.ext.getModuleEntries env i ++ regularInitAttr.ext.getModuleIREntries env i ++ builtinInitAttr.ext.getModuleEntries env i ++ builtinInitAttr.ext.getModuleIREntries env i).any (·.1 == c)',
    '  | none => false',
    'def ldAttrBad (env : Environment) (c : Name) (ci : ConstantInfo) : Option String :=',
    '  if ci.isUnsafe then some s!"{c} is unsafe" else if ci.isPartial then some s!"{c} is partial"',
    '  else if (Compiler.getImplementedBy? env c).isSome then some s!"{c} has implemented_by" else if isExtern env c then some s!"{c} is extern"',
    '  else if (getExportNameFor? env c).isSome then some s!"{c} is export" else if isNoncomputable env c then some s!"{c} is noncomputable"',
    '  else if ldIsInit env c then some s!"{c} is [init]" else none',
    'def ldChecked (env : Environment) (chk : Array Bool) (c : Name) : Option Bool :=',
    '  (env.getModuleIdxFor? c).map fun i => chk[(i : Nat)]?.getD false',
    'def ldKernelBad (env : Environment) (chk : Array Bool) (es : Array Expr) : Option String := Id.run do',
    '  let mut todo : Array Name := es.foldl (fun a e => a ++ e.getUsedConstants) #[]',
    '  let mut seen : NameSet := {}',
    '  while !todo.isEmpty do',
    '    let c := todo.back!',
    '    todo := todo.pop',
    '    if seen.contains c then continue',
    '    seen := seen.insert c',
    '    let some k := ldChecked env chk c | return some s!"{c} is not imported"',
    '    unless k do continue',
    '    let some ci := env.find? c | return some s!"{c} is missing"',
    '    if let some why := ldAttrBad env c ci then return some why',
    '    unless ci matches .thmInfo _ do',
    '      if let some v := ci.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants',
    '  return none',
    // Condition 4, toolchain side: what a toolchain function is (its longest constant prefix; X._at_.Y.spec_N is X
    // specialized inside Y), and whether it may run on import.
    'def ldBaseIn (env : Environment) (f : Name → Name) : Name → Option Name',
    '  | .anonymous => none',
    '  | .str p s => if env.contains (f (.str p s)) then some (f (.str p s)) else ldBaseIn env f p',
    '  | .num p k => if env.contains (f (.num p k)) then some (f (.num p k)) else ldBaseIn env f p',
    // A hygienic name keeps its macro scopes last (initFn._closed_5._@.M._hyg.2 is code of initFn._@.M._hyg.2, and
    // so is that name with _boxed after the scopes), so each prefix is tried with the scopes put back.
    'partial def ldBase (env : Environment) (n : Name) : Option Name :=',
    '  if env.contains n then some n',
    '  else if n.hasMacroScopes then let v := extractMacroScopes n; ldBaseIn env (fun p => { v with name := p }.review) v.name',
    '  else match n with | .str p _ | .num p _ => ldBase env p | .anonymous => none',
    'def ldAt : Name → Option Name',
    '  | .anonymous => none',
    '  | .str p s => (ldAt p).orElse fun _ => if s == "_at_" then some (.str p s) else none',
    '  | .num p _ => ldAt p',
    'def ldTrim : Name → Name',
    '  | .str p s => if s == "_boxed" || s == "_redArg" || "spec_".isPrefixOf s then ldTrim p else .str p s',
    '  | n => n',
    'def ldAtLast : Name → Option Name',
    '  | .anonymous => none',
    '  | .str p s => if s == "_at_" then some (.str p s) else ldAtLast p',
    '  | .num p _ => ldAtLast p',
    'def ldCtx (n : Name) : Name := match ldAtLast n with | some a => ldTrim (n.replacePrefix a .anonymous) | none => n',
    'def ldEffectful (env : Environment) (ty : Expr) : Bool := Id.run do',
    '  let mut todo := ty.getUsedConstants',
    '  let mut seen : NameSet := {}',
    '  while !todo.isEmpty do',
    '    let c := todo.back!',
    '    todo := todo.pop',
    '    if seen.contains c then continue',
    '    seen := seen.insert c',
    '    if ldMarks.contains c then return true',
    '    match env.find? c with',
    '    | some (.defnInfo v) => todo := todo ++ v.value.getUsedConstants',
    '    | some (.inductInfo v) => for k in v.ctors do todo := todo ++ ((env.find? k).map (·.type.getUsedConstants)).getD #[]',
    '    | _ => pure ()',
    '  return false',
    'def ldFamily : Expr → Bool',
    '  | .forallE _ d b _ => !d.isSort && ldFamily b',
    '  | e => e.isSort',
    'def ldFirstOrder : Expr → Bool',
    '  | .forallE _ d b bi => (bi.isInstImplicit || !(d matches .forallE ..) || ldFamily d) && ldFirstOrder b',
    '  | _ => true',
    // The compiler's own borrowed reads (it alone emits them, from array loops and indexing) are checked as the safe
    // function each one is, less the reference count.
    'def ldTwin (b : Name) : Name :=',
    '  if b == `Array.ugetBorrowed then `Array.uget else if b == `Array.getInternalBorrowed then `Array.getInternal',
    '  else if b == `Array.get!InternalBorrowed then `Array.get!Internal else b',
    'partial def ldPureBad (env : Environment) (chk : Array Bool) (dup impl : NameSet) (n : Name) (ctx := false) : Option String := Id.run do',
    '  let (x, y?) := match ldAt n with | some a => (a.getPrefix, some (ldTrim (n.replacePrefix a .anonymous))) | none => (n, none)',
    '  let some b := ldBase env x | return some s!"{n} is not a toolchain function"',
    // a listing constant named like a toolchain IR-only function would lend its type to the toolchain code
    '  if dup.contains b || ldChecked env chk b != some false then return some s!"{b} is not a toolchain function only"',
    '  unless if y?.isSome then b == x else (n.replacePrefix b .anonymous).components.all (fun c => c == `_boxed || c == `_redArg) do return some s!"{n} is code inside {b}"',
    '  let some ci := env.find? (ldTwin b) | return some s!"{b} is missing"',
    '  if ci.isUnsafe && (ctx || !impl.contains b) then return some s!"{b} is unsafe"',
    '  if ldEffectful env ci.type then return some s!"{b} has effects or reads an Environment"',
    '  if let some y := y? then',
    '    unless ldFirstOrder ci.type do',
    '      if let some why := ldPureBad env chk dup impl y true then return some s!"{n} specializes {b} inside {y}: {why}"',
    '  return none',
    // Condition 4, checked side: one IR body. Every variable it reads (reference counting aside) and every let in it.
    'def ldArgVars (ys : Array IR.Arg) : Array Nat := ys.filterMap fun | .var x => some x.idx | _ => none',
    'def ldExprVars : IR.Expr → Array Nat',
    '  | .ctor _ ys | .fap _ ys | .pap _ ys => ldArgVars ys',
    '  | .reuse x _ _ ys | .ap x ys => #[x.idx] ++ ldArgVars ys',
    '  | .reset _ x | .proj _ x | .uproj _ x | .sproj _ _ x | .box _ x | .unbox x | .isShared x => #[x.idx]',
    '  | .lit _ => #[]',
    'partial def ldScan (b : IR.FnBody) (uses : Array Nat) (lets : Array (Nat × IR.Expr)) : Array Nat × Array (Nat × IR.Expr) :=',
    '  match b with',
    '  | .vdecl x _ e k => ldScan k (uses ++ ldExprVars e) (lets.push (x.idx, e))',
    '  | .jdecl _ _ v k => let (u, l) := ldScan v uses lets; ldScan k u l',
    '  | .set x _ y k => ldScan k (uses.push x.idx ++ ldArgVars #[y]) lets',
    '  | .uset x _ y k | .sset x _ _ y _ k => ldScan k (uses ++ #[x.idx, y.idx]) lets',
    '  | .setTag x _ k => ldScan k (uses.push x.idx) lets',
    '  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => ldScan k uses lets',
    '  | .case _ x _ alts => alts.foldl (fun (u, l) a => ldScan a.body u l) (uses.push x.idx, lets)',
    '  | .ret y => (uses ++ ldArgVars #[y], lets)',
    '  | .jmp _ ys => (uses ++ ldArgVars ys, lets)',
    '  | .unreachable => (uses, lets)',
    'partial def ldRet : IR.FnBody → Option Nat',
    '  | .ret (.var x) => some x.idx',
    '  | .case .. | .jmp .. | .unreachable | .ret _ => none',
    '  | b => ldRet b.body',
    // What the body calls or closes over, or why not. An AttributeImpl's add and erase are not followed when the
    // closure is read nowhere else and the AttributeImpl goes only to registerBuiltinAttribute, nor are closed terms
    // only they capture; a closed term that makes such a closure (mk) is walked except for the closure it returns, and
    // one made by a call is walked whole. ST take and put only on the simp map.
    'def ldBodyBad (b : IR.FnBody) (mk : Bool) : Except String (Array Name × Array Name) := do',
    '  let (uses, lets) := ldScan b #[] #[]',
    '  let n (x : Nat) := (uses.filter (· == x)).size',
    '  let mut skip : Array Nat := #[]',
    '  if mk then',
    '    let some r := ldRet b | throw "a closure maker that does not return one closure"',
    '    unless n r == 1 do throw "a closure maker that uses its closure"',
    '    skip := skip.push r',
    '  for (c, e) in lets do',
    '    if let .ctor i ys := e then',
    '      if i.name == `Lean.AttributeImpl.mk then',
    '        unless ys.size == 3 && n c == 1 && lets.any (fun | (_, .fap f zs) => ldIsReg f `Lean.registerBuiltinAttribute && zs[0]? == some (.var ⟨c⟩) | _ => false) do',
    '          throw "an AttributeImpl not passed straight to registerBuiltinAttribute"',
    '        for y in ys.extract 1 3 do',
    '          if let .var v := y then',
    '            unless n v.idx == (ys.filter (· == y)).size do throw "an add or erase closure used elsewhere"',
    '            skip := skip.push v.idx',
    '            if let some (_, .pap _ zs) := lets.find? (·.1 == v.idx) then',
    '              for z in zs do',
    '                if let .var a := z then',
    '                  if n a.idx == (zs.filter (· == z)).size && lets.any (fun | (x, .fap _ ws) => x == a.idx && ws.isEmpty | _ => false) then skip := skip.push a.idx',
    '  let refs := lets.filterMap fun | (x, .fap `Lean.Meta.simpExtensionMapRef #[]) => some x | _ => none',
    '  let mut walk := #[]',
    '  let mut makers := #[]',
    '  for (x, e) in lets do',
    '    match e with',
    '    | .ap .. => throw "applies a closure"',
    '    | .fap f ys | .pap f ys =>',
    '      if f == `Lean.Meta.simpExtensionMapRef && ys.isEmpty then continue',
    '      if f == `ST.Prim.Ref.take || f == `ST.Prim.Ref.put then',
    '        unless e matches .fap .. && (match (ys[2]? : Option IR.Arg) with | some (.var r) => refs.contains r.idx | _ => false) do throw s!"{f} on a reference other than simpExtensionMapRef"',
    '        continue',
    '      if skip.contains x then',
    '        if e matches .pap .. then continue',
    '        if ys.isEmpty then makers := makers.push f; continue',
    '      walk := walk.push f',
    '    | _ => pure ()',
    '  return (walk, makers)',
    // Every IR copy the interpreter could run for n: the module's .ir entries, its .olean ones and (xir) those of a
    // `module` file's exported and server parts.
    'def ldIRDecls (env : Environment) (xir : NameMap (Array IR.Decl)) (i : ModuleIdx) (n : Name) : Array IR.Decl :=',
    '  (IR.declMapExt.getModuleIREntries env i ++ IR.declMapExt.getModuleEntries env i).filter (·.name == n) ++ (xir.find? n).getD #[]',
    'def ldIRBad (env : Environment) (chk : Array Bool) (dup impl : NameSet) (xir : NameMap (Array IR.Decl)) (start : Name) : Option String := Id.run do',
    '  let mut todo : Array (Name × Bool) := #[(start, false)]',
    '  let mut seen : Array (Name × Bool) := #[]',
    '  while !todo.isEmpty do',
    '    let (n, mk) := todo.back!',
    '    todo := todo.pop',
    '    if seen.contains (n, mk) then continue',
    '    seen := seen.push (n, mk)',
    // The first module to load a name owns it, so a name two modules carry runs whichever copy the importer loads first.
    '    if dup.contains n then return some s!"{n} is defined in more than one module"',
    '    let some i := env.getModuleIdxFor? n | return some s!"{n} has no module"',
    '    if !(chk[(i : Nat)]?.getD false) then',
    '      if ldRegs.any (ldIsReg n) then continue',
    '      if let some why := ldPureBad env chk dup impl n then return some why',
    '      continue',
    // listing code is named after a declaration of its own module, so it cannot stand for a toolchain function
    '    unless (ldBase env (ldCtx n)).any (fun b => env.getModuleIdxFor? b == some i) do return some s!"{n} is not code of a declaration in its own module"',
    // the interpreter may call n._boxed where the IR names n (review of 16 Dec, finding 3), and looks for it in n's
    // module whether or not the module lists the name (review 3)
    '    if (env.getModuleIdxFor? (n.str "_boxed")).isSome || !(ldIRDecls env xir i (n.str "_boxed")).isEmpty then todo := todo.push (n.str "_boxed", mk)',
    '    let ds := ldIRDecls env xir i n',
    '    if ds.isEmpty then return some s!"{n} has no IR"',
    '    for d in ds do',
    '      match d with',
    '      | .fdecl (body := b) .. =>',
    '        match ldBodyBad b mk with',
    '        | .error why => return some s!"{n}: {why}"',
    '        | .ok (w, c) => todo := todo ++ w.map (·, false) ++ c.map (·, true)',
    '      | _ => return some s!"{n} is extern"',
    '  return none',
    // All four conditions for one regular entry: the registration functions it calls, or why it is refused.
    'def ldInit (env : Environment) (chk : Array Bool) (dup impl : NameSet) (xir : NameMap (Array IR.Decl)) (decl fn : Name) : Except String (Array Name) := do',
    '  let f := if fn.isAnonymous then decl else fn',
    '  let some ci := env.find? f | throw s!"{f} is missing"',
    '  let some (ss, is) := (ci.value? (allowOpaque := true)).bind (ldChain · 0) | throw s!"{f} is not a chain of registration calls"',
    '  unless ldLinked ss do throw s!"{f}: the simp attribute, its extension and the simp map entry do not match"',
    '  if let some why := ldAttrBad env f ci then throw why',
    '  if let some why := ldKernelBad env chk (ss.foldl (fun a (_, xs, _) => a ++ xs) is) then throw why',
    '  if let some why := ldIRBad env chk dup impl xir f then throw why',
    '  return ss.map (·.1)',
    // Module parts (header). A constant of the exported or server part agrees with the private part's: same name,
    // universe parameters, type, kind and value, or the axiom the toolchain exports for a theorem, definition or opaque.
    // (ConstantInfo has no BEq before 4.35; reducibility hints only order unfolding, so they are not compared.)
    'def ldSame (c d : ConstantInfo) : Bool :=',
    '  c.name == d.name && c.levelParams == d.levelParams && c.type == d.type && match c, d with',
    '    | .axiomInfo a, .axiomInfo b => a.isUnsafe == b.isUnsafe',
    '    | .axiomInfo a, .thmInfo _ | .axiomInfo a, .defnInfo _ | .axiomInfo a, .opaqueInfo _ => a.isUnsafe || !(d.isUnsafe || d.isPartial)',
    '    | .defnInfo a, .defnInfo b => a.value == b.value && a.safety == b.safety && a.all == b.all',
    '    | .thmInfo a, .thmInfo b => a.value == b.value && a.all == b.all',
    '    | .opaqueInfo a, .opaqueInfo b => a.value == b.value && a.isUnsafe == b.isUnsafe && a.all == b.all',
    '    | .quotInfo _, .quotInfo _ => true',
    '    | .inductInfo a, .inductInfo b => a.numParams == b.numParams && a.numIndices == b.numIndices && a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested && a.isRec == b.isRec && a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive',
    '    | .ctorInfo a, .ctorInfo b => a.induct == b.induct && a.cidx == b.cidx && a.numParams == b.numParams && a.numFields == b.numFields && a.isUnsafe == b.isUnsafe',
    '    | .recInfo a, .recInfo b => a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices && a.numMotives == b.numMotives && a.numMinors == b.numMinors && a.k == b.k && a.isUnsafe == b.isUnsafe && a.rules.map (fun r => (r.ctor, r.nfields, r.rhs)) == b.rules.map (fun r => (r.ctor, r.nfields, r.rhs))',
    '    | _, _ => false',
    // The entries parts ds hold for extension x, cast to the type x stores, as the toolchain casts them on import.
    'def ldRaw (ds : Array ModuleData) (x : Name) : Array EnvExtensionEntry :=',
    '  ds.foldl (fun a d => d.entries.foldl (fun a (n, es) => if n == x then a ++ es else a) a) #[]',
    'unsafe def ldCastImpl (α : Type) (es : Array EnvExtensionEntry) : Array α := unsafeCast es',
    '@[implemented_by ldCastImpl] opaque ldCast (α : Type) (es : Array EnvExtensionEntry) : Array α',
    'def ldFile (p : System.FilePath) (s : String) : System.FilePath := ⟨p.toString ++ s⟩',
    // Why the parts importers can load for module i are refused, or none. ps is the .olean alone, or a `module` file's
    // exported, server and private parts; ir is X.ir, if there is one.
    'def ldName (s : String) : Name := (s.splitOn ".").foldl (fun n c => if !c.isEmpty && c.all Char.isDigit then .num n c.toNat! else .str n c) .anonymous',
    'def ldIrExts : List Name := [IR.declMapExt.name, regularInitAttr.ext.name, ldName "_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt"]',
    'def ldPartsBad (env : Environment) (i : Nat) (ps : Array ModuleData) (ir : Option ModuleData) : Option String := Id.run do',
    '  for p in ps do',
    '    unless p.constNames == p.constants.map (·.name) do return some "a part whose constNames do not name its constants, in order"',
    '  if let some d := ir then',
    '    unless ps.size == 3 do return some "a non-module .olean with an .ir beside it, which an importer can load in its place"',
    '    unless d.constNames.isEmpty && d.constants.isEmpty do return some "an .ir that carries constants"',
    '    for (x, _) in d.entries do',
    '      unless ldIrExts.contains x do return some s!"an .ir with {x} entries, which only an .olean part carries"',
    '  let some pv := ps[2]? | return none',
    '  unless ps.all (·.isModule) do return some "a non-module .olean with .olean.server and .olean.private beside it, which leanchecker replays in its place"',
    '  let mut priv : NameMap ConstantInfo := {}',
    '  for c in pv.constants do priv := priv.insert c.name c',
    '  let names : NameSet := (pv.constNames ++ pv.extraConstNames).foldl (·.insert ·) {}',
    '  for p in ps.extract 0 2 ++ ir.toArray do',
    '    unless p.imports == pv.imports do return some "parts that import different modules"',
    '    for c in p.constants do',
    '      let some d := priv.find? c.name | return some s!"{c.name} is not in the private part"',
    '      unless ldSame c d do return some s!"{c.name} differs from the private part"',
    '    for n in p.extraConstNames do',
    '      unless names.contains n do return some s!"{n} is not a name of the private part"',
    '    for d in ldCast IR.Decl (ldRaw #[p] IR.declMapExt.name) do',
    '      unless (env.getModuleIdxFor? d.name).map (fun j => (j : Nat)) == some i do return some s!"IR for {d.name}, which is not a name of this module"',
    '  return none',
    // Hooks (header).
    `def ldShow : List Name := [${HOOK_SHOW.map((n) => `ldName ${JSON.stringify(n)}`).join(', ')}]`,
    `def ldKeyed : List Name := [${HOOK_KEYED.map((n) => `ldName ${JSON.stringify(n)}`).join(', ')}]`,
    `def ldRefused : List Name := [${HOOK_REFUSED.map((n) => `ldName ${JSON.stringify(n)}`).join(', ')}]`,
    // Evaluating n on import only makes a closure: every IR copy the interpreter could pick takes a parameter.
    'def ldClosure (env : Environment) (dup : NameSet) (xir : NameMap (Array IR.Decl)) (n : Name) : Bool :=',
    '  match env.getModuleIdxFor? n with',
    '  | some i => let ds := ldIRDecls env xir i n ++ ldIRDecls env xir i (n.str "_boxed"); !dup.contains n && !ds.isEmpty && ds.all (·.params.size > 0)',
    '  | none => false',
    // Conditions 3 and 4 for code an importer runs without asking for it.
    'def ldRunBad (env : Environment) (chk : Array Bool) (dup impl : NameSet) (xir : NameMap (Array IR.Decl)) (n : Name) : Option String :=',
    '  match env.find? n with',
    '  | none => some s!"{n} is missing"',
    '  | some ci => (ldAttrBad env n ci).orElse fun _ => (ldKernelBad env chk (ci.value? (allowOpaque := true)).toArray).orElse fun _ => ldIRBad env chk dup impl xir n',
    // A quoted name (Name.mkStrN, Name.str, Name.anonymous), as syntax elaborates one, or none.
    'partial def ldNameLit (e : Expr) : Option Name :=',
    '  let as := e.getAppArgs',
    '  let ss := as.filterMap fun | .lit (.strVal s) => some s | _ => none',
    '  match e.getAppFn with',
    '  | .const f _ =>',
    '    if f == ``Name.anonymous && as.isEmpty then some .anonymous',
    '    else if f == ``Name.str && as.size == 2 && ss.size == 1 then (ldNameLit as[0]!).map (·.str ss[0]!)',
    '    else if f.toString == s!"Lean.Name.mkStr{as.size}" && ss.size == as.size then some (ss.foldl (fun n s => .str n s) .anonymous)',
    '    else none',
    '  | _ => none',
    'partial def ldDescrRefs : Expr → Array Expr',
    '  | .app f a => (if f.isConstOf ``ParserDescr.parser then #[a] else #[]) ++ ldDescrRefs f ++ ldDescrRefs a',
    '  | .lam _ t b _ | .forallE _ t b _ => ldDescrRefs t ++ ldDescrRefs b',
    '  | .letE _ t v b _ => ldDescrRefs t ++ ldDescrRefs v ++ ldDescrRefs b',
    '  | .mdata _ e | .proj _ _ e => ldDescrRefs e',
    '  | _ => #[]',
    // A ParserDescr names raw parsers by data (ParserDescr.parser), which import evaluates: only toolchain ones pass.
    'def ldDescrBad (env : Environment) (chk : Array Bool) (n : Name) : Option String := Id.run do',
    '  let mut todo := #[n]',
    '  let mut seen : NameSet := {}',
    '  while !todo.isEmpty do',
    '    let c := todo.back!',
    '    todo := todo.pop',
    '    if seen.contains c || ldChecked env chk c != some true then continue',
    '    seen := seen.insert c',
    '    let some v := (env.find? c).bind (·.value? (allowOpaque := true)) | continue',
    '    for a in ldDescrRefs v do',
    '      match ldNameLit a with',
    '      | some p => if ldChecked env chk p != some false then return some s!"{c} names {p} as a parser, which is not a toolchain parser"',
    '      | none => return some s!"{c} names a parser by an expression"',
    '    todo := todo ++ v.getUsedConstants',
    '  return none',
    // Every hook entry in parts ds: extension, declaration, key, whether the key is the listing's own, why refused.
    'def ldHooks (env : Environment) (chk : Array Bool) (dup impl : NameSet) (xir : NameMap (Array IR.Decl)) (bk : Name → Bool) (ds : Array ModuleData) : Array (Name × Name × Name × Bool × Option String) := Id.run do',
    '  let own (k : Name) := !bk k && ldChecked env chk (if (`app).isPrefixOf k then k.replacePrefix `app .anonymous else k) == some true',
    '  let run := ldRunBad env chk dup impl xir',
    '  let mut out : Array (Name × Name × Name × Bool × Option String) := #[]',
    '  for x in ldShow ++ ldKeyed do',
    '    for e in ldCast (ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry) (ldRaw ds x) do',
    '      let (k, d) := match e with | .global e | .scoped _ e => (e.key, e.declName)',
    '      let why := if ldShow.contains x then run d else if own k then (if ldClosure env dup xir d then none else run d)',
    '        else some s!"{d} would run on {k}, syntax the listing does not declare, and what it returns is elaborated"',
    '      out := out.push (x, d, k, own k, why)',
    '  let px := Parser.parserExtension.ext.name',
    '  for e in ldCast (ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry) (ldRaw ds px) do',
    '    match e with',
    '    | .global (.parser c d ..) | .scoped _ (.parser c d ..) => out := out.push (px, d, c, false, (run d).orElse fun _ => ldDescrBad env chk d)',
    '    | _ => pure ()',
    // The printer evaluates any constant of type ParserDescr named as a syntax kind, registered or not.
    '  for c in (ds.back?.map (·.constants)).getD #[] do',
    '    if (c.type.isConstOf ``ParserDescr || c.type.isConstOf ``TrailingParserDescr) && !out.any (·.2.1 == c.name) then',
    '      out := out.push (``ParserDescr, c.name, c.name, true, run c.name)',
    '  let cx := Compiler.CSimp.ext.ext.name',
    '  for e in ldCast (ScopedEnvExtension.Entry Compiler.CSimp.Entry) (ldRaw ds cx) do',
    '    let (f, t) := match e with | .global e | .scoped _ e => (e.fromDeclName, e.toDeclName)',
    '    out := out.push (cx, t, f, own f, if own f then none else run t)',
    '  for e in ldCast AttributeExtensionOLeanEntry (ldRaw ds attributeExtension.name) do',
    '    out := out.push (attributeExtension.name, e.ref, e.builderId, true, none)',
    '  for x in ldRefused do',
    '    let n := (ldRaw ds x).size',
    '    if n > 0 then out := out.push (x, x, x, false, some s!"{n} entries of an extension that runs the declarations they name in the importer")',
    '  return out',
    'def main : IO UInt32 := do',
    '  if ← isInitializerExecutionEnabled then throw <| IO.userError "initializer execution is on: refusing to import"',
    '  searchPathRef.set ((← findSysroot) / "lib" / "lean" :: ldRoots)',
    '  let env ← importModules ldImports {} (loadExts := false)',
    '  let sp ← searchPathRef.get',
    '  let mut cache : NameMap NameSet := {}',
    '  let mut n : Nat := 0',
    '  let mut pub : Nat := 0',
    '  let mut nBad : Nat := 0',
    '  let mut nInit : Nat := 0',
    '  let mut nDup : Nat := 0',
    '  let mut nOk : Nat := 0',
    '  let mut nHook : Nat := 0',
    '  let mut nHookBad : Nat := 0',
    '  let mut nPart : Nat := 0',
    // Which modules are checked, and the toolchain's implemented_by targets, for the [init] checks below.
    '  let chk ← env.header.moduleNames.mapM fun m => do return ldUntrusted.contains ((← sp.filterM fun r => (modToFilePath r m "olean").pathExists).headD "")',
    '  let mut impl : NameSet := {}',
    '  for i in [0:env.header.moduleNames.size] do',
    '    unless chk[i]! do',
    '      for (_, t) in Compiler.implementedByAttr.ext.getModuleEntries env i do impl := impl.insert t',
    // Module parts (header): every checked module's parts, read once; a `module` file's exported and server IR joins
    // the IR walk (xir).
    '  let mut parts : Array (Array ModuleData) := #[]',
    '  let mut xir : NameMap (Array IR.Decl) := {}',
    '  for i in [0:env.header.moduleNames.size] do',
    '    if !chk[i]! then',
    '      parts := parts.push #[]',
    '      continue',
    '    let m := env.header.moduleNames[i]!',
    '    let base := modToFilePath ((← sp.filterM fun r => (modToFilePath r m "olean").pathExists).headD "") m "olean"',
    '    let hs ← (ldFile base ".server").pathExists',
    '    let hp ← (ldFile base ".private").pathExists',
    '    let ps ← if hs && hp then pure ((← readModuleDataParts #[base, ldFile base ".server", ldFile base ".private"]).map (·.1)) else pure #[env.header.moduleData[i]!]',
    // X.ir (with X.ir.sig from 4.33): an importer that loads no .olean part of the module takes its data from it
    '    let (irf, sig) := (base.withExtension "ir", base.withExtension "ir.sig")',
    '    let ir ← if ← sig.pathExists then pure ((← readModuleDataParts #[sig, irf]).map (·.1))[1]? else if ← irf.pathExists then pure (some (← readModuleData irf).1) else pure none',
    '    parts := parts.push ps',
    '    if let some why := (if hs != hp then some "an .olean.server or .olean.private without the other, which leanchecker replays in its place" else ldPartsBad env i ps ir) then',
    '      nPart := nPart + 1',
    `      IO.println s!"LDPART ${nonce} {ldN m} {ldHex why}"`,
    '    for p in ps.extract 0 (ps.size - 1) do',
    '      for x in ldCast IR.Decl (ldRaw #[p] IR.declMapExt.name) do xir := xir.insert x.name (((xir.find? x.name).getD #[]).push x)',
    '  let bkSet ← Parser.builtinSyntaxNodeKindSetRef.get',
    '  unless bkSet.contains ``Lean.Parser.Term.app do throw <| IO.userError "the builtin syntax kinds are not loaded"',
    '  let bk (k : Name) : Bool := bkSet.contains k',
    // Names a checked module carries (constants, IR names) that another module carries too.
    '  let mut own : Std.HashMap Name Nat := {}',
    '  let mut dup : NameSet := {}',
    '  for i in [0:env.header.moduleNames.size] do',
    '    if chk[i]! then',
    '      let d := env.header.moduleData[i]!',
    '      for c in d.constNames ++ d.extraConstNames ++ (IR.declMapExt.getModuleIREntries env i ++ IR.declMapExt.getModuleEntries env i).map (·.name) do',
    '        match own.get? c with',
    '        | some j => if j != i then dup := dup.insert c',
    '        | none => own := own.insert c i',
    '  for i in [0:env.header.moduleNames.size] do',
    '    unless chk[i]! do',
    '      let d := env.header.moduleData[i]!',
    '      for c in d.constNames ++ d.extraConstNames do',
    '        if own.contains c then dup := dup.insert c',
    // The whole import closure, each module with the folder it loaded from. A module found in two folders could load
    // from one here and another in leanchecker, so it fails the audit.
    '  for i in [0:env.header.moduleNames.size] do',
    '    let m := env.header.moduleNames[i]!',
    '    let roots ← sp.filterM fun r => (modToFilePath r m "olean").pathExists',
    '    let root := roots.headD ""',
    '    if roots.length != 1 then',
    '      nDup := nDup + 1',
    `      IO.println s!"LDDUP ${nonce} {ldN m}"`,
    '    let checked := ldUntrusted.contains root',
    `    IO.println s!"LDMOD ${nonce} {if checked then 1 else 0} {ldN m} {ldHex root.toString} {ldHex (modToFilePath root m "olean").toString}"`,
    '    unless checked do continue',
    // What runInitAttrs would run on import: regular entries (IR ones too) and builtin ones. Policy 5 accepts a regular
    // entry that only registers an extension (ldInit); the rest is refused with the reason.
    // A `module` file's exported and server parts (xs) can carry entries of their own (header).
    '    let xs := parts[i]!.extract 0 (parts[i]!.size - 1)',
    '    let reg := regularInitAttr.ext.getModuleEntries env i',
    '    for (decl, fn) in reg ++ (regularInitAttr.ext.getModuleIREntries env i ++ ldCast (Name × Name) (ldRaw xs regularInitAttr.ext.name)).filter (!reg.contains ·) do',
    '      match (if reg.contains (decl, fn) then ldInit env chk dup impl xir decl fn else .error "an [init] entry found only in the IR, or the exported or server part") with',
    '      | .ok fs =>',
    '        nOk := nOk + 1',
    `        IO.println s!"LDINITOK ${nonce} {ldN decl} {",".intercalate (fs.toList.map ldN)}"`,
    '      | .error why =>',
    '        nInit := nInit + 1',
    `        IO.println s!"LDINIT ${nonce} {ldN decl} {ldHex why}"`,
    '    for (decl, _) in builtinInitAttr.ext.getModuleEntries env i ++ builtinInitAttr.ext.getModuleIREntries env i ++ ldCast (Name × Name) (ldRaw xs builtinInitAttr.ext.name) do',
    '      nInit := nInit + 1',
    `      IO.println s!"LDINIT ${nonce} {ldN decl} {ldHex "builtin_initialize"}"`,
    // Hooks (header): every tagged declaration in any part, and why a refused one is refused.
    '    for (x, decl, key, o, why?) in ldHooks env chk dup impl xir bk parts[i]! do',
    '      nHook := nHook + 1',
    `      IO.println s!"LDHOOK ${nonce} {ldN x} {ldN decl} {ldN key} {if o then 1 else 0}"`,
    '      if let some why := why? then',
    '        nHookBad := nHookBad + 1',
    `        IO.println s!"LDHOOKBAD ${nonce} {ldN x} {ldN decl} {ldHex why}"`,
    // every declaration (defs, opaques, axioms, private ones), so an unused sorry or custom axiom is still caught
    '    for name in env.header.moduleData[i]!.constNames, ci in env.header.moduleData[i]!.constants do',
    // Allowed axioms are matched by name, so only the toolchain may declare them: a checked module that does (a
    // `prelude` file's own `axiom propext : False`) is bad, whatever the declaration is.
    '      if ldAllowed.contains name then',
    '        nBad := nBad + 1',
    `        IO.println s!"LDBAD ${nonce} {ldN name} {ldN name}"`,
    '      let (axs, c) := (ldAxioms env name).run cache',
    '      cache := c',
    // A name another module carries too: import keeps one copy (a theorem over an axiom of its type, say), so this
    // module's own copy is scanned as well; an importer of this module alone gets it.
    '      let mut axs := axs',
    '      if dup.contains name then',
    '        if ci matches .axiomInfo _ then axs := axs.insert name',
    '        for u in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do',
    '          let (s, c) := (ldAxioms env u).run cache',
    '          cache := c',
    '          for a in s do axs := axs.insert a',
    '      for a in axs do',
    '        unless ldAllowed.contains a do',
    '          nBad := nBad + 1',
    `          IO.println s!"LDBAD ${nonce} {ldN name} {ldN a}"`,
    '      unless ldMods.contains m do continue',
    '      unless (env.find? name) matches some (.thmInfo _) do continue',
    '      n := n + 1',
    '      if !name.isInternal then',
    '        pub := pub + 1',
    `        IO.println s!"LDAX ${nonce} {ldJoin axs}"`,
    `  IO.println s!"LDAUDIT ${nonce} theorems={n} named={pub} bad={nBad} init={nInit} mods={env.header.moduleNames.size} dup={nDup} initok={nOk} hook={nHook} hookbad={nHookBad} part={nPart}"`,
    '  return 0',
    '',
  ].join('\n');
}

/** Named theorems per axiom set, [{ axioms, theorems }], sorted by set. `sets` holds one sorted axiom list per theorem
 *  or is a census to merge (per-module runs). */
export function censusOf(sets) {
  const by = new Map();
  for (const x of sets) {
    const [axioms, n] = Array.isArray(x) ? [x, 1] : [x.axioms, x.theorems];
    by.set(axioms.join(','), { axioms, theorems: (by.get(axioms.join(','))?.theorems ?? 0) + n });
  }
  return [...by.keys()].sort().map((k) => by.get(k));
}

const H = '((?:[0-9a-f]{2})+)';
const hex = (h) => Buffer.from(h, 'hex').toString('utf8');
/** Each marker's line, whole: hex fields only, so a name cannot add, split or hide a marker. */
const MARKERS = {
  LDBAD: [`${H} ${H}`, (x) => ({ theorem: hex(x[1]), axiom: hex(x[2]) })],
  LDINIT: [`${H} ${H}`, (x) => `${hex(x[1])}: ${hex(x[2])}`],
  LDINITOK: [`${H} (${H.slice(1, -1)}(?:,${H.slice(1, -1)})*)`, (x) => ({ decl: hex(x[1]), registers: x[2].split(',').map(hex) })],
  LDMOD: [`([01]) ${H} ${H} ${H}`, (x) => ({ module: hex(x[2]), checked: x[1] === '1', root: hex(x[3]), path: hex(x[4]) })],
  LDDUP: [H, (x) => hex(x[1])],
  LDAX: [`(-|${H}(?:,${H.slice(1, -1)})*)`, (x) => (x[1] === '-' ? [] : x[1].split(',').map(hex).sort())],
  LDPART: [`${H} ${H}`, (x) => ({ module: hex(x[1]), why: hex(x[2]) })],
  LDHOOK: [`${H} ${H} ${H} ([01])`, (x) => ({ ext: hex(x[1]), decl: hex(x[2]), key: hex(x[3]), own: x[4] === '1' })],
  LDHOOKBAD: [`${H} ${H} ${H}`, (x) => ({ ext: hex(x[1]), decl: hex(x[2]), why: hex(x[3]) })],
  LDAUDIT: ['theorems=(\\d+) named=(\\d+) bad=(\\d+) init=(\\d+) mods=(\\d+) dup=(\\d+) initok=(\\d+) hook=(\\d+) hookbad=(\\d+) part=(\\d+)', (x) => x.slice(1, 11).map(Number)],
};

/** Reads only the lines that carry `nonce` (an [init] block's forgery without it is ignored). Every such line must
 *  parse whole and LDAUDIT's counts must match the lines read; anything else lands in `malformed`, which fails the
 *  audit. Null without exactly one LDAUDIT line. */
export function parseAudit(text, nonce) {
  if (!NONCE.test(nonce)) throw new Error('parseAudit needs a 32-hex nonce');
  const got = Object.fromEntries(Object.keys(MARKERS).map((k) => [k, []]));
  const malformed = [];
  // The program prints a module's LDHOOKBAD lines after its LDMOD line, each right after its own LDHOOK line, so each
  // refused hook gets that module and that key.
  let mod = null;
  let key = null;
  for (const line of text.split(/\r?\n/)) {
    if (!line.includes(nonce)) continue;
    const tag = line.slice(0, line.indexOf(' '));
    const x = Object.hasOwn(MARKERS, tag) && line.match(new RegExp(`^${tag} ${nonce} ${MARKERS[tag][0]}$`));
    if (!x) { malformed.push(line); continue; }
    const v = MARKERS[tag][1](x);
    if (tag === 'LDMOD') mod = v.module;
    if (tag === 'LDHOOK') key = v.key;
    got[tag].push(tag === 'LDHOOKBAD' ? { module: mod, key, ...v } : v);
    if (tag === 'LDHOOKBAD') key = null;
  }
  if (got.LDAUDIT.length !== 1) return null;
  const [theorems, named, nBad, nInit, nMods, nDup, nOk, nHook, nHookBad, nPart] = got.LDAUDIT[0];
  const counts = [['LDBAD', nBad], ['LDINIT', nInit], ['LDINITOK', nOk], ['LDMOD', nMods], ['LDDUP', nDup], ['LDAX', named], ['LDHOOK', nHook], ['LDHOOKBAD', nHookBad], ['LDPART', nPart]];
  for (const [k, want] of counts) if (got[k].length !== want) malformed.push(`${k}: ${got[k].length} lines, LDAUDIT counts ${want}`);
  return { theorems, named, bad: got.LDBAD, init: got.LDINIT, initOk: got.LDINITOK, mods: got.LDMOD, dup: got.LDDUP, census: censusOf(got.LDAX), hooks: got.LDHOOK, hookBad: got.LDHOOKBAD, partBad: got.LDPART, malformed };
}

const repoUrl = (u) => String(u ?? '').toLowerCase().replace(/\/+$/, '').replace(/\.git$/, '');

/** Olean folders, the listing's own build first, then each package's: { name, dir, trusted: { name, rev } | null }. */
export function packageDirs(repo, trustedDeps = TRUSTED_DEPS) {
  const out = [{ name: null, dir: join(repo, '.lake', 'build', 'lib', 'lean'), trusted: null }];
  const manifest = existsSync(join(repo, 'lake-manifest.json')) ? JSON.parse(readFileSync(join(repo, 'lake-manifest.json'), 'utf8')).packages ?? [] : [];
  const pk = join(repo, '.lake', 'packages');
  if (existsSync(pk)) for (const name of readdirSync(pk).sort()) {
    const p = manifest.find((x) => x.name === name);
    // A package required with subDir (Aeneas: backends/lean) builds under <package>/<subDir>/.lake.
    const sub = p?.subDir ?? '';
    if (typeof sub !== 'string' || isAbsolute(sub) || /\\|(^|\/)\.\.(\/|$)|^[A-Za-z]:/.test(sub)) continue;
    const dir = join(pk, name, sub, '.lake', 'build', 'lib', 'lean');
    const t = Object.hasOwn(trustedDeps, name) ? trustedDeps[name] : null;
    const pin = t && p?.type === 'git' && /^[0-9a-f]{40}$/.test(p.rev ?? '') && repoUrl(p.url) === t.url.toLowerCase() && Object.hasOwn(t.pins, p.rev) ? t.pins[p.rev] : null;
    out.push({ name, dir, trusted: pin && existsSync(dir) && oleanDigest(dir) === pin ? { name, rev: p.rev } : null });
  }
  return out.filter((d) => existsSync(d.dir));
}

const sha256 = (data) => createHash('sha256').update(data).digest('hex');

// Runs the toolchain's own `lean` and `leanchecker` on the built .olean files, never the lakefile, and never runs the
// listing's code: the audit program imports with initializers off, and leanchecker replays without loading extensions
// (LeanChecker.lean, finalizeImport with loadExts false). The program's own `import Lean` resolves from the toolchain
// only (no LEAN_PATH), so no listing .olean is loaded into it. `spawn` is spawnSync; tests pass a fake, and an allowlist.
// `subject` ({ repo, ref, subdir, commit }, CI's env) is what was built: only it can make a HOOKS_ACCEPTED entry accepted.
export function audit(repo, spawn = spawnSync, trustedDeps = TRUSTED_DEPS, subject = null) {
  const all = builtModules(repo);
  if (!all.length) throw new Error(`no built modules under ${repo}/.lake/build/lib/lean: run lake build first`);
  const mods = all.filter((m) => PLAIN.test(m));
  const nonce = randomBytes(16).toString('hex');
  const bin = (tool) => (process.platform === 'win32' ? join(homedir(), '.elan', 'bin', `${tool}.exe`) : tool);
  const pkgs = packageDirs(repo, trustedDeps);
  const dirs = pkgs.map((d) => d.dir);
  const env = { ...process.env };
  delete env.LEAN_PATH;
  const opts = { cwd: repo, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, env: { ...env, LEAN_PATH: dirs.join(delimiter) } };
  const run = (imports, counted) => {
    const r = spawn(bin('lean'), ['--stdin', '--run'], { ...opts, env, input: auditSource(nonce, imports, counted, dirs, pkgs.filter((d) => !d.trusted).map((d) => d.dir)) });
    const out = `${r.stdout ?? ''}\n${r.stderr ?? ''}${r.error ? `\n${r.error.message}` : ''}${r.signal ? `\nkilled by ${r.signal}` : ''}`;
    // A summary counts only from a run that finished cleanly: no exit code, signal or spawn error (ENOBUFS included).
    const clean = r.status === 0 && !r.signal && !r.error;
    return { result: clean ? parseAudit(out, nonce) : null, out, status: r.status };
  };
  let sum = mods.length ? run(mods, mods).result : null;
  if (!sum) {
    // The combined run failed, e.g. modules that can't be imported together (two executables each defining `main`): audit one at a time,
    // each counting only its own theorems, so nothing is counted twice.
    sum = { theorems: 0, named: 0, bad: [], init: [], initOk: [], mods: [], dup: [], census: [], hooks: [], hookBad: [], partBad: [], malformed: [], perModule: true };
    for (const m of mods) {
      const one = run([m], [m]);
      if (!one.result) throw new Error(`audit of ${m} did not finish (exit ${one.status}):\n${one.out.slice(-4000)}`);
      sum.theorems += one.result.theorems; sum.named += one.result.named; sum.census = censusOf([...sum.census, ...one.result.census]);
      // a dependency shared by several modules is reported by each run: keep one of each
      for (const k of ['bad', 'init', 'initOk', 'mods', 'dup', 'hooks', 'hookBad', 'partBad', 'malformed']) sum[k] = [...new Map([...sum[k], ...one.result[k]].map((x) => [JSON.stringify(x), x])).values()];
    }
  }
  // Refused hooks Kay accepted for this subject (header) are listed apart and no longer fail the audit.
  // All or nothing: exactly the named hooks, each once (a second identical registration is a hook nobody accepted).
  const hits = sum.hookBad.filter((h) => hookAcceptedFor(subject, h));
  const exact = hits.length === HOOKS_ACCEPTED.hooks.length && new Set(hits.map((h) => JSON.stringify([h.module, h.ext, h.decl, h.key, h.why]))).size === hits.length;
  const hookAccepted = exact ? hits.map((h) => ({ ...h, accepted: HOOKS_ACCEPTED.accepted })) : [];
  if (exact) sum.hookBad = sum.hookBad.filter((h) => !hookAcceptedFor(subject, h));
  // The listing's own modules must load from its own build; anything else is a substitution.
  const own = new Set(sum.mods.filter((x) => x.root === dirs[0]).map((x) => x.module));
  const unresolved = mods.filter((m) => !own.has(m));
  // Replayed: every module the closure loaded from an untrusted folder, and every .olean in those folders, imported or not,
  // so a module the closure listing missed is still replayed.
  const untrusted = pkgs.filter((d) => !d.trusted);
  const checked = [...new Map([...sum.mods.filter((x) => x.checked), ...untrusted.flatMap((d) => oleanModules(d.dir).map((x) => ({ ...x, root: d.dir })))].map((x) => [x.module, x])).values()];
  // A name leanchecker or the receipt could read differently (spaces, «», control characters) is refused.
  const odd = [...new Set([...all, ...sum.mods.map((x) => x.module), ...checked.map((x) => x.module)].filter((m) => !PLAIN.test(m)))];
  const roots = new Set(sum.mods.map((x) => x.root));
  // the same module in two untrusted folders: which copy a user's build loads need not be the one replayed
  const seen = untrusted.flatMap((d) => oleanModules(d.dir).map((x) => x.module));
  const dup = [...new Set([...sum.dup, ...seen.filter((m, i) => seen.indexOf(m) !== i)])];
  // The checked .olean files, every part leanchecker reads (exported, server, private).
  const digest = sha256(checked.map((x) => `${x.module} ${['', '.server', '.private', '.ir'].filter((s) => existsSync(x.path + s)).map((s) => sha256(readFileSync(x.path + s))).join(' ')}`).sort().join('\n'));
  // Same replay as prove's check stage, but leanchecker is called directly with LEAN_PATH: `lake env` would run the lakefile.
  const fresh = [];
  const replay = kernelReplay((_cmd, args) => {
    let r = spawn(bin('leanchecker'), [args.at(-1)], opts);
    // leanchecker can segfault while importing a large closure, before any proof is checked (lean4#17082).
    // --fresh replays the whole closure from scratch, a stricter check, so a crash gets one --fresh retry.
    if (r.signal === 'SIGSEGV' || r.status === 139 || r.status === 3221225477) {
      fresh.push(args.at(-1));
      r = spawn(bin('leanchecker'), ['--fresh', args.at(-1)], opts);
    }
    return { status: r.error ? 127 : r.status, out: `${r.stdout ?? ''}${r.stderr ?? ''}${r.error ? r.error.message : ''}${r.signal ? `killed by ${r.signal}` : ''}` };
  }, repo, checked.map((x) => x.module).filter((m) => PLAIN.test(m)), { lakeStatus: 0, auditRan: true });
  return {
    modules: all.length, checkedModules: checked.length, ...sum, hookAccepted, dup, unresolved, odd,
    exempt: pkgs.filter((d) => d.trusted && roots.has(d.dir)).map((d) => d.trusted),
    dependencies: pkgs.filter((d) => d.name && !d.trusted && checked.some((x) => x.root === d.dir)).map((d) => d.name),
    digest, replay: { ...replay, fresh }, policy: AUDIT_POLICY,
    ok: sum.bad.length === 0 && sum.init.length === 0 && sum.hookBad.length === 0 && sum.partBad.length === 0 && dup.length === 0 && sum.malformed.length === 0 && odd.length === 0 && unresolved.length === 0 && replay.ok,
  };
}

/** The package name a listing's lakeRequire block asks for, or null when it is not a [[require]] block. */
export const requireName = (lakeRequire) => lakeRequire?.match(/^name = "([^"]+)"/m)?.[1] ?? null;

/** What the lakefile and manifest at <dir> break for someone pasting the listing's lakeRequire, and any `prelude` source. Empty means fine. */
export function checkLakefile(dir, name) {
  const errors = [];
  const read = (f) => (existsSync(join(dir, f)) ? readFileSync(join(dir, f), 'utf8') : null);
  const toml = read('lakefile.toml');
  const lean = read('lakefile.lean');
  if (!toml && !lean) return ['no lakefile.toml or lakefile.lean in the listed folder'];
  // A path dependency resolves only on the author's machine: a fresh clone fails with "package directory not found".
  const paths = [];
  for (const p of JSON.parse(read('lake-manifest.json') ?? '{}').packages ?? []) if (p.type === 'path') paths.push(p.name);
  if (toml) for (const m of toml.matchAll(/^\s*path\s*=\s*"([^"]*)"/gm)) paths.push(m[1]);
  if (lean) for (const m of lean.matchAll(/^\s*require\s+(\S+)\s+from\s+"/gm)) paths.push(m[1]);
  if (paths.length) errors.push(`path dependencies (${[...new Set(paths)].join(', ')}): require them from git with a pinned rev and commit lake-manifest.json`);
  const pkg = toml ? toml.split(/^\s*\[/m)[0].match(/^\s*name\s*=\s*"([^"]+)"/m)?.[1] : lean.match(/^\s*package\s+«?([^\s»]+)»?/m)?.[1];
  if (name && pkg && pkg !== name) errors.push(`install.lakeRequire name "${name}" must match the lakefile's package name "${pkg}"`);
  // A `prelude` file skips Init and can declare core names itself (its own `axiom propext : False`), as bounties refuse.
  // The audit refuses that declaration in the .olean too; this names the file first. Comments are blanked; `prelude`
  // is a keyword, so anywhere else it is the header command.
  const pre = [];
  const walk = (d) => {
    for (const f of readdirSync(d, { withFileTypes: true })) {
      if (f.isDirectory() && f.name !== '.lake' && f.name !== '.git') walk(join(d, f.name));
      else if (f.isFile() && f.name.endsWith('.lean') && /(?<![\w.'«])prelude(?![\w'»])/.test(readFileSync(join(d, f.name), 'utf8').replace(/\/-[\s\S]*?-\/|--[^\n]*/g, ' '))) pre.push(relative(dir, join(d, f.name)).replace(/\\/g, '/'));
    }
  };
  walk(dir);
  if (pre.length) errors.push(`prelude files (${pre.join(', ')}): a listing must import Init, so drop \`prelude\``);
  return errors;
}

/** What a listing points at: { repo: owner/repo, ref: its version, subdir }. */
export const listingSubject = (e) => ({ repo: `${e.repository.owner}/${e.repository.repo}`, ref: e.version, subdir: e.install?.lakeRequire?.match(/^subDir = "([^"]*)"/m)?.[1] ?? '' });

/** Why a receipt or record was not made for this listing's repository and folder, or null. */
export function subjectError(r, listing) {
  const s = listingSubject(listing);
  if (r.repo !== s.repo) return `checked ${r.repo}, listing is ${s.repo}`;
  if (r.subdir !== s.subdir) return `checked subdir "${r.subdir}", listing has subdir "${s.subdir}"`;
  return null;
}

/** Pure: the kernel-checks map with one passing receipt recorded under its slug, keys sorted. The receipt must come
 *  from run `run` under the current audit policy and name this listing's repository, folder and version. */
export function recordReceipt(checks, r, run, listing) {
  if (!r.ok) throw new Error('the run did not pass the audit: nothing to record');
  if (!SAFE.slug.test(r.slug ?? '') || r.slug === 'manual') throw new Error('the receipt names no listing: dispatch with the slug input');
  if (!/^[0-9a-f]{40}(?:[0-9a-f]{24})?$/.test(r.commit ?? '')) throw new Error('the receipt has no full commit');
  if (r.policy !== AUDIT_POLICY) throw new Error(`the receipt is from audit policy ${r.policy ?? 1}, current is ${AUDIT_POLICY}: run the check again`);
  if (!/^[0-9a-f]{64}$/.test(r.digest ?? '') || !Array.isArray(r.exempt)) throw new Error('the receipt has no artifact digest or exempt list');
  const tcBad = toolchainError(r.toolchain);
  if (tcBad) throw new Error(`the receipt's ${tcBad}`);
  if (listing?.slug !== r.slug) throw new Error(`no listing "${r.slug}" in registry/ecosystem.json`);
  const wrong = subjectError(r, listing) ?? (r.ref !== listing.version && r.commit !== listing.version ? `checked ${r.ref}, listing is at ${listing.version}` : null);
  if (wrong) throw new Error(`the receipt is not for this listing: ${wrong}`);
  const id = run?.match(/\/actions\/runs\/(\d+)$/)?.[1];
  if (String(r.runId) !== id) throw new Error(`the receipt says run ${r.runId}, not run ${id}`);
  const next = { ...checks, [r.slug]: { ...Object.fromEntries(PROVENANCE.filter((k) => r[k] !== undefined).map((k) => [k, r[k]])), axioms: r.allowed, run } };
  return Object.fromEntries(Object.keys(next).sort().map((k) => [k, next[k]]));
}

/** Why a GitHub Actions run (gh api repos/<repo>/actions/runs/<id>) is not a finished, passing verify-listing run, or null. */
export function runError(info, ghRepo = 'kaylum54/lean-directory') {
  if (info?.repository?.full_name !== ghRepo) return `the run is in ${info?.repository?.full_name}, not ${ghRepo}`;
  if (info.path !== '.github/workflows/verify-listing.yml') return `the run is of ${info.path}, not .github/workflows/verify-listing.yml`;
  if (info.status !== 'completed' || info.conclusion !== 'success') return `the run is ${info.status}, ${info.conclusion}`;
  return null;
}

// Every field a record copies from its receipt under the same name; recordReceipt adds axioms (the receipt's allowed) and run.
const PROVENANCE = ['repo', 'ref', 'subdir', 'commit', 'toolchain', 'policy', 'digest', 'exempt', 'dependencies', 'checkedModules', 'checkedAt', 'modules', 'theorems', 'named', 'census', 'hookAccepted', 'ok'];

/** Why a kernel-checks.json record is not what its run produced: the run must pass (runError) and its receipt
 *  artifact must name the same run and match the record field for field. Null when it is. */
export function provenanceError(rec, info, receipt, ghRepo) {
  const bad = runError(info, ghRepo);
  if (bad) return bad;
  if (!receipt) return 'the run has no receipt artifact (expired or never uploaded)';
  if (receipt.ok !== true) return 'the run\'s receipt did not pass';
  const id = rec.run?.match(/\/actions\/runs\/(\d+)$/)?.[1];
  if (String(receipt.runId) !== id) return `the receipt is from run ${receipt.runId}, the record names run ${id}`;
  const diff = PROVENANCE.filter((k) => JSON.stringify(rec[k]) !== JSON.stringify(receipt[k]));
  if (JSON.stringify(rec.axioms) !== JSON.stringify(receipt.allowed)) diff.push('axioms');
  return diff.length ? `the record differs from the run's receipt in ${diff.join(', ')}` : null;
}

/** A run's metadata and its receipt artifact (null when gh cannot download it), through the gh CLI. */
function fetchRun(ghRepo, id) {
  const api = spawnSync('gh', ['api', `repos/${ghRepo}/actions/runs/${id}`], { encoding: 'utf8' });
  if (api.status !== 0) throw new Error(`gh api failed for run ${id}: ${api.stderr}`);
  const dir = mkdtempSync(join(tmpdir(), 'ld-receipt-'));
  const dl = spawnSync('gh', ['run', 'download', id, '-R', ghRepo, '-n', 'receipt', '-D', dir], { encoding: 'utf8' });
  const file = join(dir, 'receipt.json');
  return { info: JSON.parse(api.stdout), receipt: dl.status === 0 && existsSync(file) ? JSON.parse(readFileSync(file, 'utf8')) : null };
}

const SAFE = { slug: /^[a-z0-9]+(-[a-z0-9]+)*$/, repo: /^[A-Za-z0-9-]+\/[A-Za-z0-9._-]+$/, ref: /^[A-Za-z0-9._][A-Za-z0-9._\/-]*$/, subdir: /^([A-Za-z0-9._-]+(\/[A-Za-z0-9._-]+)*)?$/ };

/** The one entry a pull request adds or changes, as { slug, repo, ref, subdir }. Throws unless exactly one. */
export function listingTarget(base, head) {
  const before = new Map(base.map((e) => [e.slug, JSON.stringify(e)]));
  const changed = head.filter((e) => before.get(e.slug) !== JSON.stringify(e));
  if (changed.length !== 1) throw new Error(`expected one new or changed listing, found ${changed.length}: one tool per pull request`);
  const e = changed[0];
  return { ...checkTarget({ slug: e.slug, ...listingSubject(e) }), name: requireName(e.install?.lakeRequire) ?? '' };
}

export function checkTarget(t) {
  if (t.slug !== undefined && !SAFE.slug.test(t.slug)) throw new Error(`unsafe slug: ${JSON.stringify(t.slug)}`);
  for (const k of ['repo', 'ref', 'subdir']) if (!SAFE[k].test(t[k] ?? '') || (t[k] ?? '').includes('..')) throw new Error(`unsafe ${k}: ${JSON.stringify(t[k])}`);
  return t;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === 'target') {
    // CI: prints GITHUB_OUTPUT lines for the entry to build. Dispatch passes REPO/REF/SUBDIR; a PR passes two files.
    const read = (p) => JSON.parse(readFileSync(p, 'utf8'));
    const t = process.argv[3] ? listingTarget(read(process.argv[3]), read(process.argv[4])) : checkTarget({ slug: process.env.SLUG || 'manual', repo: process.env.REPO, ref: process.env.REF, subdir: process.env.SUBDIR ?? '' });
    for (const [k, v] of Object.entries(t)) console.log(`${k}=${v}`);
  } else if (process.argv[2] === 'record') {
    // Local: node scripts/audit-listing.mjs record <run id> [owner/repo]. Folds a passing run's receipt into registry/kernel-checks.json,
    // after checking with the GitHub API that the run is a finished, passing verify-listing run.
    const [run, ghRepo = 'kaylum54/lean-directory'] = process.argv.slice(3);
    if (!/^\d+$/.test(run ?? '')) throw new Error('usage: record <run id> [owner/repo]');
    const { info, receipt } = fetchRun(ghRepo, run);
    const bad = runError(info, ghRepo);
    if (bad) throw new Error(bad);
    if (!receipt) throw new Error(`run ${run} has no receipt artifact`);
    const file = new URL('../registry/kernel-checks.json', import.meta.url);
    const listing = JSON.parse(readFileSync(new URL('../registry/ecosystem.json', import.meta.url), 'utf8')).find((e) => e.slug === receipt.slug);
    const checks = recordReceipt(JSON.parse(readFileSync(file, 'utf8')), receipt, `https://github.com/${ghRepo}/actions/runs/${run}`, listing);
    writeFileSync(file, JSON.stringify(checks, null, 2) + '\n');
    console.log('recorded; run npm run build:registry');
  } else if (process.argv[2] === 'verify-receipts') {
    // CI: node scripts/audit-listing.mjs verify-receipts <base kernel-checks.json>. Each record new or changed since the base must
    // come from a passing verify-listing run whose receipt it matches; a record with run null is a maintainer assertion.
    // No base is an error, never a skip: a base commit without the file is passed as a file holding {}.
    if (!process.argv[3]) throw new Error('usage: verify-receipts <base kernel-checks.json> (a file holding {} when the base has none)');
    const base = JSON.parse(readFileSync(process.argv[3], 'utf8'));
    const checks = JSON.parse(readFileSync(new URL('../registry/kernel-checks.json', import.meta.url), 'utf8'));
    const errors = [];
    for (const [slug, rec] of Object.entries(checks)) {
      if (JSON.stringify(base[slug]) === JSON.stringify(rec)) continue;
      if (rec.run === null) { console.log(`${slug}: maintainer assertion, checked locally with no CI run`); continue; }
      if (rec.policy !== AUDIT_POLICY) { errors.push(`${slug}: a new or changed record needs audit policy ${AUDIT_POLICY}`); continue; }
      const m = String(rec.run).match(/^https:\/\/github\.com\/([^/]+\/[^/]+)\/actions\/runs\/(\d+)$/);
      if (!m) { errors.push(`${slug}: run is not an Actions run URL`); continue; }
      const { info, receipt } = fetchRun(m[1], m[2]);
      const bad = provenanceError(rec, info, receipt, 'kaylum54/lean-directory');
      if (bad) errors.push(`${slug}: ${bad}`);
      else console.log(`${slug}: matches run ${m[2]}`);
    }
    for (const e of errors) console.log(`FAIL: ${e}`);
    process.exitCode = errors.length ? 1 : 0;
  } else if (process.argv[2] === 'toolchain') {
    // CI, before the build: node scripts/audit-listing.mjs toolchain <lean-toolchain contents>
    const bad = toolchainError(process.argv[3]);
    console.log(bad ? `FAIL: lean-toolchain: ${bad}` : `toolchain: ${process.argv[3]}`);
    process.exitCode = bad ? 1 : 0;
  } else if (process.argv[2] === 'lakefile') {
    // CI, before the build: node scripts/audit-listing.mjs lakefile <dir> [requireName]
    const errors = checkLakefile(resolve(process.argv[3]), process.argv[4] || null);
    console.log(errors.length ? errors.map((e) => `FAIL: ${e}`).join('\n') :'lakefile: no path dependencies, name matches, no prelude files');
    process.exitCode = errors.length ? 1 : 0;
  } else {
    const repo = resolve(process.argv[2] ?? '.');
    const outAt = process.argv.indexOf('--out');
    // the closure's module paths are this machine's; the receipt keeps the counts, packages and digest
    const toolchain = existsSync(join(repo, 'lean-toolchain')) ? readFileSync(join(repo, 'lean-toolchain'), 'utf8').trim() : null;
    // CI's audit job installs $TC, but elan runs the lean this folder's lean-toolchain names (a file from the build job,
    // after the listing's own build ran): they must agree for the receipt to name the toolchain that ran.
    if (process.env.TC && process.env.TC !== toolchain) throw new Error(`lean-toolchain names ${toolchain}, the audit job installed ${process.env.TC}`);
    if (toolchainError(toolchain)) throw new Error(`lean-toolchain: ${toolchainError(toolchain)}`);
    const { mods: _closure, ...res } = audit(repo, spawnSync, TRUSTED_DEPS, { repo: process.env.REPO, ref: process.env.REF, subdir: process.env.SUBDIR ?? '', commit: process.env.COMMIT });
    // CI's audit step sets SLUG, REPO, REF, SUBDIR and COMMIT, and Actions sets GITHUB_REPOSITORY and GITHUB_RUN_ID, so the
    // receipt names its subject and its run, and `record` can check both before folding it into registry/kernel-checks.json.
    const runId = /^\d+$/.test(process.env.GITHUB_RUN_ID ?? '') ? Number(process.env.GITHUB_RUN_ID) : null;
    const receipt = {
      slug: process.env.SLUG ?? null, repo: process.env.REPO ?? null, ref: process.env.REF ?? null, subdir: process.env.SUBDIR ?? '', commit: process.env.COMMIT ?? null, toolchain,
      ...res, allowed: ALLOWED, checkedAt: new Date().toISOString(),
      runId, run: runId ? `https://github.com/${process.env.GITHUB_REPOSITORY}/actions/runs/${runId}` : null,
    };
    if (outAt > 0) writeFileSync(process.argv[outAt + 1], JSON.stringify(receipt, null, 2) + '\n');
    console.log(`${res.ok ? 'PASS' : 'FAIL'}: ${res.theorems} theorems (${res.named} named) in ${res.modules} modules, ${res.bad.length} on non-standard axioms`);
    console.log(`  audited and replayed ${res.checkedModules} modules from the listing${res.dependencies.map((d) => `, ${d}`).join('')}; trusted as built: the Lean toolchain${res.exempt.map((e) => `, ${e.name} at ${e.rev}`).join('')}`);
    for (const b of res.bad.slice(0, 50)) console.log(`  ${JSON.stringify(b.theorem)} uses ${JSON.stringify(b.axiom)}`);
    for (const d of res.initOk) console.log(`  [init] ${d.decl} only registers (${d.registers.join(', ')}): accepted`);
    for (const d of res.init.slice(0, 50)) console.log(`  [init] ${d}: refused, it would run on import`);
    for (const d of res.hooks.slice(0, 50)) console.log(`  hook ${d.ext}: ${d.decl} on ${d.key}${d.own ? ' (the listing\'s own)' : ''}`);
    for (const d of res.hookAccepted) console.log(`  hook ${d.ext}: ${d.decl} in ${d.module} accepted by decision (${d.accepted}), ${d.why}`);
    for (const d of res.hookBad.slice(0, 50)) console.log(`  hook ${d.ext}: ${d.decl}${d.module ? ` in ${d.module}` : ''} refused, ${d.why}`);
    for (const d of res.partBad.slice(0, 50)) console.log(`  module ${d.module}: ${d.why}: refused`);
    for (const d of res.odd.slice(0, 50)) console.log(`  module ${JSON.stringify(d)} has a name leanchecker could read differently: refused`);
    for (const d of res.malformed.slice(0, 50)) console.log(`  audit output did not parse: ${JSON.stringify(d.slice(0, 200))}`);
    for (const d of res.dup.slice(0, 50)) console.log(`  ${d} has an .olean in more than one folder: refused`);
    for (const d of res.unresolved.slice(0, 50)) console.log(`  ${d} did not load from the listing's own build: refused`);
    if (!res.replay.ok) console.log(`  kernel replay (leanchecker) failed on ${res.replay.failedModule}, exit ${res.replay.exitCode}:\n${res.replay.log}`);
    process.exitCode = res.ok ? 0 : 1;
  }
}
