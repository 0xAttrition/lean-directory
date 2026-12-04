// `lean-solana audit-annotations <dir>`: every `// @lean-theorem <FQN>` comment in the Rust files under
// `dir` must name a theorem that exists in the Lean spec sources. A comment check only: it proves nothing
// about the Rust code, which is what `prove` is for.
import fs from 'node:fs';
import path from 'node:path';

function files(dir, ext) {
  const out = [];
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    if (e.name === 'target' || e.name.startsWith('.')) continue;
    const p = path.join(dir, e.name);
    if (e.isDirectory()) out.push(...files(p, ext));
    else if (e.name.endsWith(ext)) out.push(p);
  }
  return out.sort();
}

/** Fully qualified theorem and lemma names declared in Lean source text. */
export function leanTheorems(text) {
  const names = new Set();
  const stack = []; // namespace parts or section markers
  for (const line of text.split(/\r?\n/)) {
    let m;
    if ((m = line.match(/^\s*namespace\s+([\w.]+)/))) stack.push(...m[1].split('.').map((p) => ({ ns: p, of: m[1] })));
    else if ((m = line.match(/^\s*(?:noncomputable\s+)?section\b\s*([\w.]*)/))) stack.push({ section: m[1] });
    else if ((m = line.match(/^\s*end\b\s*([\w.]*)\s*$/))) {
      const top = stack[stack.length - 1];
      if (top && 'ns' in top) { const n = top.of.split('.').length; stack.splice(stack.length - n, n); } else stack.pop();
    } else if ((m = line.match(/^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\s+([\w.'_]+)/))) {
      const ns = stack.filter((x) => 'ns' in x).map((x) => x.ns);
      names.add(m[1].startsWith('_root_.') ? m[1].slice(7) : [...ns, m[1]].join('.'));
    }
  }
  return names;
}

/**
 * @param {string} dir Rust sources to scan
 * @param {string[]} leanDirs spec package dirs (each holds `<Lib>.lean` and `<Lib>/`)
 */
export function auditAnnotations(dir, leanDirs) {
  const known = new Set();
  for (const d of leanDirs) for (const f of files(d, '.lean')) for (const n of leanTheorems(fs.readFileSync(f, 'utf8'))) known.add(n);
  const annotations = [];
  for (const f of files(dir, '.rs')) {
    fs.readFileSync(f, 'utf8').split(/\r?\n/).forEach((line, i) => {
      const m = line.match(/\/\/\s*@lean-theorem\s+([\w.']+)/);
      if (m) annotations.push({ file: path.relative(dir, f).split(path.sep).join('/'), line: i + 1, fqn: m[1], resolved: known.has(m[1]) });
    });
  }
  const unresolved = annotations.filter((a) => !a.resolved);
  return { ok: annotations.length > 0 && unresolved.length === 0, annotationCount: annotations.length, unique: new Set(annotations.map((a) => a.fqn)).size, unresolved, annotations };
}
