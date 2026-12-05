// Pure text generation for the Lean side: external-function models, the bridge file, the lakefile,
// and parsing of `lake build` output. No I/O here so every piece is unit-tested.
import { authorSpecDef, NO_PANIC, SPECS } from './specs.mjs';

export const ALLOWED_AXIOMS = ['propext', 'Classical.choice', 'Quot.sound'];

/** Crate module name from Aeneas split output (`public import VaultSpecsCore.Types` in Funs.lean). */
export function crateModule(funsText) {
  const m = funsText.match(/^public import (\w+)\.Types$/m);
  if (!m) throw new Error('not an Aeneas -split-files Funs.lean (no "public import <Crate>.Types")');
  return m[1];
}

/** Lean namespace of the crate (`namespace vault_specs_core`). */
export function crateNamespace(funsText) {
  const m = funsText.match(/^namespace (\w+)$/m);
  if (!m) throw new Error('Funs.lean has no crate namespace');
  return m[1];
}

/** Map of relative def name -> body text for every `def` in Funs.lean. */
export function parseFuns(funsText) {
  const defs = new Map();
  let name = null;
  let body = [];
  const flush = () => { if (name) defs.set(name, body.join('\n')); };
  for (const line of funsText.split('\n')) {
    const m = line.match(/^def (\S+)/);
    if (m) { flush(); name = m[1]; body = [line]; continue; }
    if (/^(\/--|@\[|end |theorem |namespace )/.test(line)) { flush(); name = null; body = []; continue; }
    if (name) body.push(line);
  }
  flush();
  return defs;
}

const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');

/** The function and every crate def it reaches, so the proof script can unfold all of them. */
export function reachableDefs(defs, start) {
  const seen = new Set([start]);
  const queue = [start];
  while (queue.length) {
    const body = defs.get(queue.shift()) ?? '';
    for (const other of defs.keys()) {
      if (seen.has(other)) continue;
      if (new RegExp(`(?<![\\w.])${esc(other)}(?![\\w.])`).test(body)) { seen.add(other); queue.push(other); }
    }
  }
  return [...seen];
}

/** Rust path `token_vault::withdraw` -> Lean relative name `token_vault.withdraw`. */
export const leanName = (rustPath) => rustPath.split('::').join('.');
/** Theorem short name for an obligation. */
export const theoremShort = (rustPath) => `${rustPath.split('::').join('_')}_refines`;

/**
 * Explicit binder names of a translated def, from its header (`def f\n  (a : T) (b c : U) :\n  Result R\n  := do`).
 * Throws for implicit or instance binders (generic functions), which a no-panic statement cannot quantify.
 */
export function binderNames(defText) {
  const header = defText.replace(/^def \S+/, '').split(/\n\s*:=|\s:=\s/)[0];
  const names = [];
  let i = 0;
  for (;;) {
    while (/\s/.test(header[i] ?? '')) i++;
    const open = header[i];
    if (open !== '(' && open !== '{' && open !== '[' && open !== '⦃') break;
    if (open !== '(') throw new Error('generic functions (implicit or instance arguments) are not supported by no-panic');
    let depth = 0;
    let j = i;
    for (; j < header.length; j++) {
      if (header[j] === '(') depth++;
      else if (header[j] === ')' && --depth === 0) break;
    }
    if (j >= header.length) throw new Error('could not read the function header');
    const group = header.slice(i + 1, j);
    const colon = group.indexOf(' : ');
    if (colon < 0) throw new Error('could not read the function header');
    names.push(...group.slice(0, colon).trim().split(/\s+/));
    i = j + 1;
  }
  if (!/^\s*:/.test(header.slice(i))) throw new Error('could not read the function header');
  if (names.some((n) => !/^[A-Za-z_][A-Za-z0-9_']*$/.test(n))) throw new Error('could not read the argument names');
  return names;
}

/**
 * `∀ x0 x1, _root_.ns.f x0 x1 ⦃ _ => _root_.True ⦄`: the function returns (no panic, overflow or divergence) on
 * every input. Only the arity comes from the crate: its own argument names could shadow the function path.
 */
export function noPanicStatement(fq, defText) {
  const xs = binderNames(defText).map((_, i) => `x${i}`);
  const call = [`_root_.${fq}`, ...xs].join(' ');
  return `${xs.length ? `∀ ${xs.join(' ')}, ` : ''}${call} ⦃ _ => _root_.True ⦄`;
}

// Lean models for std functions Aeneas leaves as `axiom`. Each is the plain meaning of the Rust function;
// they are listed under `trusted` in every receipt.
const EXTERNAL_MODELS = [
  [/^U(\d+)\.Insts\.CoreConvertTryFromU\d+TryFromIntError\.try_from$/, (m) => `core.num.tryFromUScalar .U${m[1]}`],
  [/^core\.option\.Option\.Insts\.CoreOpsTry_traitTry\.branch$/,
    () => 'fun o => match o with | none => Aeneas.Std.Result.ok (.Break none) | some x => Aeneas.Std.Result.ok (.Continue x)'],
  // `T` is a binder before the colon, so the body takes only the residual.
  [/^core\.option\.Option\.Insts\.CoreOpsTry_traitFromResidualOptionNever\.from_residual$/, () => 'fun _ => Aeneas.Std.Result.ok none'],
  [/^core\.result\.Result\.ok$/,
    () => 'fun r => match r with | .Ok x => Aeneas.Std.Result.ok (some x) | .Err _ => Aeneas.Std.Result.ok none'],
];

/**
 * Turn Aeneas's FunsExternal_Template.lean into FunsExternal.lean: replace each `axiom` we have a model
 * for with a `def`. Unknown externals stay axioms, so `#print axioms` reports them if a proof uses them.
 */
export function fillExternals(templateText) {
  const lines = templateText.split('\n');
  const out = [];
  const modeled = [];
  for (let i = 0; i < lines.length; i++) {
    if (!/^axiom\b/.test(lines[i])) { out.push(lines[i]); continue; }
    // An axiom block runs until the next blank line. Its name is the first token after `axiom`.
    let j = i;
    while (j + 1 < lines.length && lines[j + 1].trim() !== '') j++;
    const block = lines.slice(i, j + 1);
    const name = block.join(' ').replace(/^axiom\s+/, '').split(/\s/)[0];
    const hit = EXTERNAL_MODELS.map(([re, body]) => [name.match(re), body]).find(([m]) => m);
    if (hit) {
      modeled.push(name);
      block[0] = block[0].replace(/^axiom/, 'def');
      block[block.length - 1] += ` :=\n  ${hit[1](hit[0])}`;
    }
    out.push(...block);
    i = j;
  }
  return { text: out.join('\n').replace(/^-- This is a template file.*\n/m, ''), modeled };
}

/**
 * Bridge.lean: one statement per obligation, proved by the family script (or a builder proof).
 * Expected.lean: the same statements elaborated with no user imports. lean/Audit.lean compares every
 * bridge theorem's type with it, since a user import can redefine a statement macro.
 * In an author run (`customSpec`, every obligation `author.<op>`) both files import the author's `CustomSpec`
 * module and state `_root_.CustomSpec.<op>_spec`, so a same-named definition under ProveBridge or Expected
 * can never be the statement. The proof is the builder's `UserProofs.<short>` when there is one, else prove_refines.
 * A no-panic obligation states `noPanicStatement` (generated here, never read from a file), proved the same way.
 * @param {{ module: string, ns: string, defs: Map<string,string>, obligations: {slug,function}[], userProofs?: {modules: string[], theorems: Set<string>}, customSpec?: boolean }} o
 */
export function bridgeLean({ module, ns, defs, obligations, userProofs, modeled = [], customSpec = false }) {
  if (obligations.some((o) => (authorSpecDef(o.slug) !== null) !== customSpec)) throw new Error('author.* specs need --spec-file, and an author run holds only author.* specs');
  // Author and no-panic theorems use prove_refines directly, so they need ProveLib.Common (the family libs import it).
  const libs = customSpec ? ['CustomSpec', 'ProveLib.Common']
    : [...new Set(obligations.map((o) => (o.slug === NO_PANIC ? 'ProveLib.Common' : SPECS[o.slug].lib)))];
  const head = [`import ${module}.Funs`, ...libs.map((l) => `import ${l}`), ...(userProofs?.modules ?? []).map((m) => `import ${m}`),
    'open Aeneas Aeneas.Std Aeneas.Std.WP Result',
    '-- u128 fee and share arithmetic needs more than the default 200000 heartbeats.',
    'set_option maxHeartbeats 2000000', '', 'namespace ProveBridge'];
  const lines = [...head];
  const ranges = [];
  const planned = [];
  for (const o of obligations) {
    const spec = SPECS[o.slug];
    const rel = leanName(o.function);
    const short = theoremShort(o.function);
    if (!defs.has(rel)) { planned.push({ ...o, theorem: `ProveBridge.${short}`, status: 'not-attempted', reason: `no translated function ${rel}` }); continue; }
    const fq = `${ns}.${rel}`;
    const unfold = [...reachableDefs(defs, rel).map((d) => `${ns}.${d}`), ...modeled.map((m) => `_root_.${m}`)];
    if (customSpec || o.slug === NO_PANIC) {
      let statement;
      if (customSpec) statement = `_root_.${authorSpecDef(o.slug)}`;
      else {
        // Aeneas models allocation (Vec::with_capacity, vec![x; n], push) as succeeding where Rust panics or Solana aborts.
        const allocs = reachableDefs(defs, rel).some((d) => /(?<![\w.])alloc\./.test(defs.get(d) ?? ''));
        if (allocs) {
          planned.push({ ...o, theorem: `ProveBridge.${short}`, status: 'failed', reason: 'no-panic: the function allocates (it calls alloc.*, such as Vec), and the translation models allocation as always succeeding, so a no-panic result would not hold on Solana' });
          continue;
        }
        try { statement = noPanicStatement(fq, defs.get(rel)); } catch (e) {
          planned.push({ ...o, theorem: `ProveBridge.${short}`, status: 'failed', reason: `no-panic: ${e.message}` });
          continue;
        }
      }
      // The builder's proof when there is one; otherwise the shared script, with the author definition unfolded first.
      const proof = userProofs?.theorems.has(short) ? [`  UserProofs.${short}`]
        : customSpec ? ['  by', `  unfold ${statement}`, `  prove_refines [${unfold.join(', ')}] [${statement}]`]
          : [`  by prove_refines [${unfold.join(', ')}] []`];
      const start = lines.length + 1;
      lines.push(`-- ${o.slug}: ${o.function}`, `theorem ${short} : ${statement} :=`, ...proof, '');
      ranges.push({ theorem: `ProveBridge.${short}`, start, end: lines.length });
      planned.push({ ...o, theorem: `ProveBridge.${short}`, status: 'pending', statement });
      continue;
    }
    const usesEnc = spec.enc !== false;
    const specs = [spec.spec, ...(spec.unfold ?? []), ...(usesEnc ? ['henc'] : [])];
    const proof = userProofs?.theorems.has(short)
      ? `UserProofs.${short}${usesEnc ? ' enc henc' : ''}`
      : `by ${spec.tactic ?? 'prove_refines'} [${unfold.join(', ')}] [${specs.join(', ')}]`;
    const start = lines.length + 1;
    lines.push(`-- ${o.slug}: ${o.function}`, `${spec.macro} ${short} ${fq} :=`, `  ${proof}`, '');
    ranges.push({ theorem: `ProveBridge.${short}`, start, end: lines.length });
    planned.push({ ...o, theorem: `ProveBridge.${short}`, status: 'pending' });
  }
  lines.push('end ProveBridge', '');
  const userImports = new Set((userProofs?.modules ?? []).map((m) => `import ${m}`));
  const expected = [...head.filter((l) => !userImports.has(l)).slice(0, -1), 'namespace Expected',
    ...planned.filter((p) => p.status === 'pending')
      .map((p) => (p.statement ? `theorem ${theoremShort(p.function)} : ${p.statement} := by sorry`
        : `${SPECS[p.slug].macro} ${theoremShort(p.function)} ${ns}.${leanName(p.function)} := by sorry`)),
    'end Expected', ''];
  // `statement` only feeds Expected.lean; the check stage reports obligations without it.
  return { text: lines.join('\n') + '\n', expected: expected.join('\n'), ranges, planned: planned.map(({ statement, ...p }) => p) };
}

/** lakefile.toml for the warm workspace. Aeneas (and Mathlib through it) come from the pinned install. */
export function lakefile(module, hasUserProofs, hasCustomSpec = false) {
  const lib = (name, srcDir, extra = '') => `[[lean_lib]]\nname = "${name}"\nsrcDir = "${srcDir}"\n${extra}`;
  return [
    'name = "leansvm_prove"', '',
    '[[require]]', 'name = "aeneas"', 'path = "../aeneas-lean"', '',
    lib('VaultSpecs', 'specs'), lib('ShareMath', 'specs'), lib('AmmMath', 'specs'), lib('SvmModel', 'specs'), lib('ProveLib', 'lib'),
    lib(module, 'gen', `globs = ["${module}.+"]\n`),
    hasUserProofs ? lib('UserProofs', 'user', 'globs = ["UserProofs.+"]\n') : '',
    hasCustomSpec ? lib('CustomSpec', 'custom') : '',
    lib('Bridge', 'gen'), lib('Expected', 'gen'),
  ].join('\n');
}

/**
 * Parse `lake build` output: errors per Bridge.lean theorem line range (others under `*`), and sorry
 * warnings outside Expected.lean.
 */
const EXPECTED_FILE = 'gen/Expected';

export function parseLakeOutput(output, ranges) {
  const msgs = [];
  let cur = null;
  for (const line of output.split('\n')) {
    const m = line.match(/^(error|warning|info): (?:\S*?)(Bridge|[\w/]+)\.lean:(\d+):(\d+): ?(.*)$/);
    if (m) {
      cur = { level: m[1], file: m[2], line: Number(m[3]), text: m[5] };
      msgs.push(cur);
    } else if (/^(error|warning|info|✖|⚠|✔|Build|Some required)/.test(line) || /^\s*\[\d+\/\d+\]/.test(line)) {
      cur = null;
    } else if (cur) {
      cur.text += `\n${line}`;
    }
  }
  const failures = new Map();
  for (const m of msgs.filter((x) => x.level === 'error')) {
    const r = m.file.endsWith('Bridge') ? ranges.find((x) => m.line >= x.start && m.line <= x.end) : null;
    const key = r ? r.theorem : '*';
    failures.set(key, [...(failures.get(key) ?? []), m.text.trim()]);
  }
  // The generated gen/Expected.lean holds `sorry` by design: its statements are only compared, never used
  // as proofs. Only that exact path is exempt.
  const sorryWarnings = msgs.filter((x) => x.level === 'warning' && x.file !== EXPECTED_FILE && /declaration uses 'sorry'/.test(x.text)).length;
  return { failures, sorryWarnings };
}

/**
 * Parse lean/Audit.lean output: `@@AUDIT@@ <short> <same> <axiom,axiom>` per obligation, and one
 * `@@AUDIT_USER@@ <axiom,axiom>` line for every declaration in the builder proof modules together.
 * `user` is null when that line is missing. `refs` maps each short name to every `@@AUDIT_REF@@ <short>
 * true|false` result (author specs: does the statement mention the function), so a duplicate stays visible.
 */
export function parseAudit(output) {
  const out = new Map();
  for (const m of output.matchAll(/^@@AUDIT@@ (\S+) (true|false) ?(\S*)$/gm)) {
    out.set(m[1], { same: m[2] === 'true', axioms: m[3] ? m[3].split(',') : [] });
  }
  const u = /^@@AUDIT_USER@@ ?(\S*)$/m.exec(output);
  out.user = u ? (u[1] ? u[1].split(',') : []) : null;
  out.refs = new Map();
  for (const m of output.matchAll(/^@@AUDIT_REF@@ (\S+) (true|false)$/gm)) out.refs.set(m[1], [...(out.refs.get(m[1]) ?? []), m[2] === 'true']);
  return out;
}

// Module names the tool generates; a builder file with one of these names is refused.
export const RESERVED_PROOF_FILES = ['Expected.lean', 'Audit.lean', 'Bridge.lean'];

// Builder proof files may only state and prove theorems. Defence in depth: Audit.lean's statement check
// is the real guard. Anything that can change syntax, run code at build time, add axioms or weaken the
// kernel check is refused. The scan is over raw text on purpose: stripping comments and strings first
// would hide code inside `s!"{...}"` interpolation or behind a char literal `'"'`. The cost is that the
// word `import` anywhere but the start of a line is refused, even inside a comment.
const BANNED = [
  /\bmeta\b/,
  /^\s*module\b/,
  /\bimport\s+all\b/,
  /\b(macro|macro_rules|syntax|notation|notation3|binder_predicate|infix|infixl|infixr|prefix|postfix|elab|elab_rules|axiom|set_option|implemented_by|extern|opaque|partial|initialize|builtin_initialize|run_cmd|run_elab|run_meta|run_tac|attribute|instance|declare_syntax_cat|register_simp_attr|simproc|dsimproc|simproc_decl|dsimproc_decl|builtin_simproc|builtin_dsimproc|builtin_simproc_decl)\b/,
  // Every `#` command (`#guard`, `#eval`, `#check`, ...): several evaluate a term while the module elaborates.
  // Aeneas scalar literals (`32#usize`, `5#u64`) pass; any other `#word` after a digit is refused, because Lean
  // lexes `#eval` as its own token, so `2#eval ...` ends the term and runs as a command.
  /(?<!\d)#[A-Za-z_]\w*|\d#(?![ui](?:8|16|32|64|128|size)\b)[A-Za-z_]\w*/,
  // Compiled evaluation (`decide +native`, `native_decide`, `Lean.ofReduceBool`) and anything IO or unsafe:
  // `(act : IO Unit).run ()` runs an IO action from a term that #guard or native evaluation computes.
  /\bnative\w*|[rR]educe(Bool|Nat)\b|\b(IO|EIO|BaseIO)\b|unsafe/,
  /\bopen\b[^\n]*\bin\b/,
  /\bLean\.(Elab|Meta|Parser|Compiler|Environment|Kernel)\b/,
  // `\b` treats `_` as a word character, so `by_elab` (runs IO while elaborating) slipped past the list above.
  /elab|simproc/i,
  /\bbuiltin_\w+/,
];
// Declaration attributes are an allowlist: `@[init]`, `@[command_elab]` and the like run code at import or
// elaboration time. Only the attributes the shipped proof library uses (packages/prove/lean/ProveLib) pass.
// `simp` only adds the lemma to the simp set; it runs no code.
const ALLOWED_ATTRIBUTES = /^(?:(?:local|scoped)\s+)?(step|scalar_tac|simp)(\s|$)/;

/** Problems with `@[...]` attributes in a whole file (they may span lines). */
function lintAttributes(text) {
  const problems = [];
  const lineOf = (i) => text.slice(0, i).split('\n').length;
  const read = new Set();
  for (const m of text.matchAll(/@\[([^[\]]*)\]/g)) {
    read.add(m.index);
    for (const a of m[1].split(',').map((s) => s.trim())) {
      if (!ALLOWED_ATTRIBUTES.test(a)) problems.push(`line ${lineOf(m.index)}: attribute \`@[${a}]\` is not allowed in proof files (allowed: step, scalar_tac, simp)`);
    }
  }
  // Anything else starting `@[`: unterminated, or with nested brackets the scan above cannot read.
  for (const m of text.matchAll(/@\[/g)) if (!read.has(m.index)) problems.push(`line ${lineOf(m.index)}: an attribute prove cannot read is not allowed in proof files`);
  return problems;
}

const ALLOWED_IMPORT =/^(Aeneas|Mathlib(\.\w+)*|ProveLib(\.\w+)*|VaultSpecs(\.\w+)*|ShareMath(\.\w+)*|AmmMath(\.\w+)*|SvmModel(\.\w+)*|UserProofs(\.\w+)*|[A-Z]\w*\.(Funs|Types|FunsExternal))$/;

/**
 * Problems in one builder proof file; empty when it passes. `customSpec`: an author run, where a proof file
 * may also import the author's `CustomSpec` module (it is never allowed otherwise).
 */
export function lintUserProof(text, { customSpec = false } = {}) {
  const problems = [];
  for (const [i, line] of text.split(/\r?\n/).entries()) {
    const imp = line.match(/^\s*import\s+(.*)$/);
    if (imp && !/\bimport\s+all\b/.test(line)) {
      for (const m of imp[1].trim().split(/\s+/)) {
        if (!ALLOWED_IMPORT.test(m) && !(customSpec && m === 'CustomSpec')) problems.push(`line ${i + 1}: import ${m} is not allowed`);
      }
      continue;
    }
    // `public import`, `meta import`, `/- -/ import` and the like: an import must start its line.
    if (/\bimport\b/.test(line) && !imp) problems.push(`line ${i + 1}: \`import\` is only allowed at the start of a line (this includes comments)`);
    for (const re of BANNED) {
      const hit = line.match(re);
      if (hit) problems.push(`line ${i + 1}: \`${hit[0]}\` is not allowed in proof files`);
    }
  }
  // `open <names> in` split over lines, with comments (nested block comments included) between the two.
  // A linear scan, not a regex: a regex with comment alternatives backtracks exponentially on `/- -/` runs.
  for (const m of text.matchAll(/\bopen\b/g)) {
    let j = m.index + 4;
    for (;;) {
      if (text.startsWith('--', j)) { const e = text.indexOf('\n', j); j = e < 0 ? text.length : e; continue; }
      if (text.startsWith('/-', j)) {
        let depth = 0;
        do { if (text.startsWith('/-', j)) { depth++; j += 2; } else if (text.startsWith('-/', j)) { depth--; j += 2; } else j++; } while (depth && j < text.length);
        if (depth) { j = -1; break; } // unterminated comment: refuse
        continue;
      }
      if (j - m.index > 4000) { j = -1; break; } // only names and comments for this long: refuse rather than rescan
      const w = /^(?:[\w.'«»→!]+|[\s()])/.exec(text.slice(j, j + 200));
      if (!w || (w[0] === 'in' && j > m.index + 4)) break;
      j += w[0].length;
    }
    const hit = j < 0 || /^in\b/.test(text.slice(j));
    if (hit && (j < 0 || text.slice(m.index, j).includes('\n'))) problems.push(`line ${text.slice(0, m.index).split('\n').length}: \`open ... in\` is not allowed in proof files`);
  }
  problems.push(...lintAttributes(text));
  // `«...»` quoted identifiers can spell any banned name (`Lean.«Elab»`), so the character is refused outright.
  for (const [i, line] of text.split(/\r?\n/).entries()) if (line.includes('«')) problems.push(`line ${i + 1}: quoted identifiers (\`«\`) are not allowed in proof files`);
  return problems;
}

// Same cap as registry/program-ci.mjs LIMITS.maxFileBytes.
export const MAX_SPEC_BYTES = 64 * 1024;

/**
 * Problems in an author spec file (`--spec-file`); empty when it passes. The proof-file rules, plus: no
 * `sorry` or `admit` (a spec states, it does not prove), no import of builder proofs or generated modules,
 * and at most 64 KiB. Audit.lean still audits every CustomSpec declaration's axioms on the Lean side.
 */
export function lintCustomSpec(text) {
  const problems = Buffer.byteLength(text) > MAX_SPEC_BYTES ? [`the spec file is larger than ${MAX_SPEC_BYTES} bytes`] : [];
  problems.push(...lintUserProof(text).map((p) => p.replace('in proof files', 'in spec files')));
  for (const [i, line] of text.split(/\r?\n/).entries()) {
    const imp = line.match(/^\s*import\s+(.*)$/);
    if (imp) for (const m of imp[1].trim().split(/\s+/)) if (/^UserProofs(\.|$)/.test(m)) problems.push(`line ${i + 1}: a spec file cannot import ${m}`);
    const hit = line.match(/\b(sorry\w*|admit)\b/);
    if (hit) problems.push(`line ${i + 1}: \`${hit[0]}\` is not allowed in spec files`);
  }
  return problems;
}
