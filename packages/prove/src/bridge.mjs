// Pure text generation for the Lean side: external-function models, the bridge file, the lakefile,
// and parsing of `lake build` output. No I/O here so every piece is unit-tested.
import { SPECS } from './specs.mjs';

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
 * @param {{ module: string, ns: string, defs: Map<string,string>, obligations: {slug,function}[], userProofs?: {modules: string[], theorems: Set<string>} }} o
 */
export function bridgeLean({ module, ns, defs, obligations, userProofs, modeled = [] }) {
  const libs = [...new Set(obligations.map((o) => SPECS[o.slug].lib))];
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
    const usesEnc = spec.enc !== false;
    const unfold = [...reachableDefs(defs, rel).map((d) => `${ns}.${d}`), ...modeled.map((m) => `_root_.${m}`)];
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
      .map((p) => `${SPECS[p.slug].macro} ${theoremShort(p.function)} ${ns}.${leanName(p.function)} := by sorry`),
    'end Expected', ''];
  return { text: lines.join('\n') + '\n', expected: expected.join('\n'), ranges, planned };
}

/** lakefile.toml for the warm workspace. Aeneas (and Mathlib through it) come from the pinned install. */
export function lakefile(module, hasUserProofs) {
  const lib = (name, srcDir, extra = '') => `[[lean_lib]]\nname = "${name}"\nsrcDir = "${srcDir}"\n${extra}`;
  return [
    'name = "leansvm_prove"', '',
    '[[require]]', 'name = "aeneas"', 'path = "../aeneas-lean"', '',
    lib('VaultSpecs', 'specs'), lib('ShareMath', 'specs'), lib('AmmMath', 'specs'), lib('ProveLib', 'lib'),
    lib(module, 'gen', `globs = ["${module}.+"]\n`),
    hasUserProofs ? lib('UserProofs', 'user', 'globs = ["UserProofs.+"]\n') : '',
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
 * `user` is null when that line is missing.
 */
export function parseAudit(output) {
  const out = new Map();
  for (const m of output.matchAll(/^@@AUDIT@@ (\S+) (true|false) ?(\S*)$/gm)) {
    out.set(m[1], { same: m[2] === 'true', axioms: m[3] ? m[3].split(',') : [] });
  }
  const u = /^@@AUDIT_USER@@ ?(\S*)$/m.exec(output);
  out.user = u ? (u[1] ? u[1].split(',') : []) : null;
  return out;
}

// Module names the tool generates; a builder file with one of these names is refused.
export const RESERVED_PROOF_FILES = ['Expected.lean', 'Audit.lean', 'Bridge.lean'];

// Builder proof files may only state and prove theorems. Defence in depth: Audit.lean's statement check
// is the real guard. Anything that can change syntax, run code at build time, add axioms or weaken the
// kernel check is refused.
const BANNED = [
  /\b(macro|macro_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|elab|elab_rules|axiom|set_option|native_decide|implemented_by|extern|opaque|unsafe|partial|initialize|builtin_initialize|run_cmd|run_elab|run_meta|run_tac|attribute|instance|declare_syntax_cat|register_simp_attr)\b/,
  /#(eval|exit|reduce|compile|print|check_failure)\b/,
  /\bopen\b[^\n]*\bin\b/,
  /\bLean\.(Elab|Meta|Parser|Compiler|Environment|Kernel)\b/,
];
const ALLOWED_IMPORT = /^(Aeneas|Mathlib(\.\w+)*|ProveLib(\.\w+)*|VaultSpecs(\.\w+)*|ShareMath(\.\w+)*|AmmMath(\.\w+)*|UserProofs(\.\w+)*|[A-Z]\w*\.(Funs|Types|FunsExternal))$/;

/** Problems in one builder proof file; empty when it passes. */
export function lintUserProof(text) {
  const problems = [];
  for (const [i, line] of text.split(/\r?\n/).entries()) {
    const imp = line.match(/^\s*import\s+(.*)$/);
    if (imp) {
      for (const m of imp[1].trim().split(/\s+/)) if (!ALLOWED_IMPORT.test(m)) problems.push(`line ${i + 1}: import ${m} is not allowed`);
      continue;
    }
    for (const re of BANNED) {
      const hit = line.match(re);
      if (hit) problems.push(`line ${i + 1}: \`${hit[0]}\` is not allowed in proof files`);
    }
  }
  return problems;
}
