// Turn a folder of `lean-solana prove --json` receipts into one study run, and keep the receipts.
// Usage: node scripts/study-run.mjs <slug> <receiptsDir> --label "<what this prover build is>" [--date D] [--same-prover <commit>]
// Writes studies/<slug>/runs/<date>-<commit>.json and studies/<slug>/receipts/<runId>/<fn>.json.
import { spawnSync } from 'node:child_process';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const ROOT = resolve(import.meta.dirname, '..');

/** Receipts are published: replace absolute local paths with repo-relative ones. */
export function scrub(receipt) {
  return JSON.parse(JSON.stringify(receipt).replace(/(?:\/mnt\/[a-z]|[A-Z]:)?(?:\/|\\\\)(?:Users|home|root)(?:\/|\\\\)[^"]*?(?:\/|\\\\)leansvm(?:\/|\\\\)/gi, '').replace(/\/(?:root|home\/[^/"]+)\/\.leansvm-prove\//g, '~/.leansvm-prove/'));
}

const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;

/**
 * What a receipt's proven lines rest on besides the kernel (--assume-returns contracts and --model models), or
 * null. Throws when the receipt's assumptions block, its proven lines and its trusted lines disagree, so a run
 * never shows a result without the assumptions it was proven under.
 */
export function assumesOf(r) {
  const a = r.assumptions ?? { contracts: [], models: [] };
  const n = a.contracts?.length ?? 0;
  const m = a.models?.length ?? 0;
  const where = r.obligations?.map((o) => o.function).join(', ') ?? 'receipt';
  const given = `, given ${plural(n, 'stated contract')} and ${plural(m, 'tested model')} listed under assumptions`;
  for (const line of r.proven ?? []) {
    if (n + m ? !line.endsWith(given) : line.includes(', given ')) throw new Error(`${where}: a proven line does not match the receipt's assumptions (${n} contracts, ${m} models)`);
  }
  const trusted = r.trusted ?? [];
  const stated = trusted.filter((t) => t.startsWith('Stated contract, not proven: ') || t.startsWith('Tested model, not proven: '));
  const expected = [...(a.contracts ?? []).map((c) => `Stated contract, not proven: ${c.function} `),
    ...(a.models ?? []).map((x) => `Tested model, not proven: the proof replaces the body of ${x.function} with a call to ${x.model}.`)];
  if (stated.length !== expected.length || expected.some((p) => !stated.some((t) => t.startsWith(p)))) {
    throw new Error(`${where}: the trusted lines and the assumptions block name different contracts or models`);
  }
  if ((a.models ?? []).some((x) => !x.tests?.length)) throw new Error(`${where}: a model has no passing test recorded`);
  return n + m ? { contracts: a.contracts.map((c) => c.function), models: a.models.map((x) => ({ function: x.function, model: x.model, tests: x.tests })) } : null;
}

export function toRun(receipts, { date, label, proverCommit }) {
  const seen = [...new Set(receipts.map((r) => r.gitCommit?.slice(0, 7)).filter(Boolean))];
  // A sweep can span commits that never touched the prover; main() checks that with git before passing proverCommit.
  const commits = proverCommit ? [proverCommit.slice(0, 7)] : seen;
  if (commits.length !== 1) throw new Error(`receipts come from ${commits.length} prover commits: ${commits.join(', ')}`);
  const results = receipts.flatMap((r) => {
    const assumes = assumesOf(r);
    return (r.obligations ?? []).map((o) => ({
      function: o.function, status: o.status, theorem: o.theorem,
      ...(o.status === 'proven' ? { axioms: r.verification?.axioms ?? [], ...(assumes ? { assumes } : {}) } : { reason: String(o.reason ?? r.error ?? '').slice(0, 600) }),
    }));
  });
  return { id: `${date}-${commits[0]}`, date, proverCommit: commits[0], ...(proverCommit && seen.length > 1 ? { receiptCommits: seen } : {}), label, receiptsKept: true, toolchains: receipts[0].toolchains, results: results.sort((a, b) => a.function.localeCompare(b.function)) };
}

function main() {
  const [slug, dir] = process.argv.slice(2);
  const label = process.argv[process.argv.indexOf('--label') + 1];
  if (!slug || !dir || !process.argv.includes('--label')) throw new Error('usage: node scripts/study-run.mjs <slug> <receiptsDir> --label "<label>"');
  const files = readdirSync(dir).filter((f) => f.endsWith('.json'));
  const receipts = files.map((f) => scrub(JSON.parse(readFileSync(join(dir, f), 'utf8')))).filter((r) => r.obligations);
  const dateAt = process.argv.indexOf('--date');
  const sameAt = process.argv.indexOf('--same-prover');
  const proverCommit = sameAt > 0 ? process.argv[sameAt + 1] : undefined;
  if (proverCommit) {
    for (const c of new Set(receipts.map((r) => r.gitCommit).filter(Boolean))) {
      const d = spawnSync('git', ['diff', '--quiet', proverCommit, c, '--', 'packages/prove', 'packages/cli'], { cwd: ROOT });
      if (d.status !== 0) throw new Error(`prover differs between ${proverCommit} and ${c}: not one prover build`);
    }
  }
  const run = toRun(receipts, { date: dateAt > 0 ? process.argv[dateAt + 1] : new Date().toISOString().slice(0, 10), label, proverCommit });
  const out = join(ROOT, 'studies', slug);
  mkdirSync(join(out, 'runs'), { recursive: true });
  mkdirSync(join(out, 'receipts', run.id), { recursive: true });
  writeFileSync(join(out, 'runs', `${run.id}.json`), JSON.stringify(run, null, 2) + '\n');
  // One file per function, so a study page can link each row to its receipt.
  for (const r of receipts) for (const o of r.obligations) writeFileSync(join(out, 'receipts', run.id, `${o.function.replace(/::/g, '__')}.json`), JSON.stringify(r, null, 2) + '\n');
  console.log(`${run.id}: ${run.results.filter((x) => x.status === 'proven').length}/${run.results.length} proven, ${receipts.length} receipts kept (${files.length - receipts.length} without a result skipped)`);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main();
