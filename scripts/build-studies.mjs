// Build the public study pages from studies/<slug>/study.json and studies/<slug>/runs/*.json.
// Writes apps/workbench/public/studies/index.html, studies/<slug>/index.html, studies/studies.json
// and copies kept receipts to studies/<slug>/receipts/. `--check` fails when the committed pages are stale.
import { cpSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { assumesOf } from './study-run.mjs';

const ROOT = resolve(import.meta.dirname, '..');
const SRC = join(ROOT, 'studies');
const OUT = join(ROOT, 'apps', 'workbench', 'public', 'studies');

const esc = (s) => String(s ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' })[c]);
const code = (s) => esc(s).replace(/`([^`]+)`/g, '<code>$1</code>');
const wbr = (fn) => esc(fn).replace(/::/g, '::<wbr>');
const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;
const day = (d) => new Date(`${d}T00:00:00Z`).toLocaleDateString('en-GB', { day: 'numeric', month: 'short', year: 'numeric', timeZone: 'UTC' });

/** Why the automatic proof stopped, in words, from the receipt's reason. */
export function reasonKind(reason) {
  if (/maximum recursion depth/.test(reason)) return 'The call chain is too deep for the automatic proof.';
  if (/heartbeat|deterministic timeout/i.test(reason)) return 'The automatic proof ran out of time.';
  if (/not found|unknown (constant|identifier)/i.test(reason)) return 'The function was not found in the translation.';
  if (/scalar_tac failed/.test(reason)) return 'The automatic proof could not find an arithmetic fact it needed.';
  return 'The automatic proof stopped before the end.';
}

/** One row per function in the study: proven, panics (a real condition, written by hand), beyond the prover, or not run. */
export function classify(study, run) {
  const results = new Map((run.results ?? (run.proven ?? []).map((f) => ({ function: f, status: 'proven' }))).map((r) => [r.function, r]));
  return study.functions.map((fn) => {
    const r = results.get(fn);
    const panics = study.panics?.[fn];
    if (r?.status === 'proven') {
      if (panics) throw new Error(`${study.slug}: ${fn} is proven in run ${run.id} but the study says it panics (${panics})`);
      return { fn, cls: 'proven', axioms: r.axioms, assumes: r.assumes };
    }
    if (!r) return { fn, cls: run.results ? 'not-run' : panics ? 'panics' : 'beyond', text: panics ?? (run.results ? 'No result in this run.' : 'Not proven in this run. Its reason was not kept.') };
    if (panics) return { fn, cls: 'panics', text: panics, reason: r.reason };
    return { fn, cls: 'beyond', text: reasonKind(r.reason ?? ''), reason: r.reason };
  });
}

/**
 * Refuse a run whose proven results drop or change the assumptions their kept receipts state: a result proven
 * given stated contracts or tested models must say so on the page.
 */
export function checkKeptAssumptions(slug, run, dir) {
  if (!run.receiptsKept) return;
  if (!existsSync(dir)) throw new Error(`${slug}: run ${run.id} says its receipts are kept but ${dir} does not exist`);
  for (const r of run.results ?? []) {
    if (r.status !== 'proven') continue;
    const file = join(dir, `${r.function.replace(/::/g, '__')}.json`);
    if (!existsSync(file)) throw new Error(`${slug}: run ${run.id} keeps receipts but has none for ${r.function}`);
    const want = assumesOf(JSON.parse(readFileSync(file, 'utf8')));
    if (JSON.stringify(want) !== JSON.stringify(r.assumes ?? null)) throw new Error(`${slug}: run ${run.id} result for ${r.function} does not carry the assumptions its receipt states`);
  }
}

export function counts(rows) {
  const c = { proven: 0, panics: 0, beyond: 0, 'not-run': 0, total: rows.length };
  for (const r of rows) c[r.cls]++;
  return c;
}

export function loadStudies(src = SRC) {
  if (!existsSync(src)) return [];
  return readdirSync(src, { withFileTypes: true }).filter((d) => d.isDirectory()).map((d) => {
    const study = JSON.parse(readFileSync(join(src, d.name, 'study.json'), 'utf8'));
    const runDir = join(src, d.name, 'runs');
    const runs = readdirSync(runDir).filter((f) => f.endsWith('.json')).sort().map((f) => JSON.parse(readFileSync(join(runDir, f), 'utf8')));
    if (!runs.length) throw new Error(`${d.name}: no runs`);
    for (const run of runs) checkKeptAssumptions(d.name, run, join(src, d.name, 'receipts', run.id));
    const history = runs.map((run) => ({ run, rows: classify(study, run) }));
    return { study, history, latest: history.at(-1) };
  }).sort((a, b) => b.latest.run.date.localeCompare(a.latest.run.date) || a.study.slug.localeCompare(b.study.slug));
}

const HEAD = (title, desc, url) => `<!doctype html>
<html lang="en" data-theme="dark">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)} · Lean Directory</title>
<meta name="description" content="${esc(desc)}">
<meta property="og:title" content="${esc(title)}">
<meta property="og:url" content="https://lean.directory${url}">
<meta property="og:image" content="https://lean.directory/og.png">
<meta property="og:type" content="article">
<script src="/theme.js"></script>
<link rel="icon" type="image/svg+xml" href="/mark.svg">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
<link href="https://fonts.googleapis.com/css2?family=Geist:wght@400;500;600&family=Geist+Mono:wght@400;500&family=Newsreader:opsz,wght@6..72,400&display=swap" rel="stylesheet">
<link rel="stylesheet" href="/tokens.css">
<link rel="stylesheet" href="/styles.css">
<link rel="stylesheet" href="/studies/studies.css">
</head>
<body class="cs">
<div class="ca-bar" role="note"><b>$LDR</b> CA <code>63SErNtBMa4oM2P2QFFu62YTzuNQCtxwBufH5rLHpump</code> <span>Launched by the community, not by Lean Directory.</span></div>
<a class="skip" href="#main">Skip to the content</a>
<header class="band">
  <nav class="nav" aria-label="Main">
    <a class="brand" href="/" aria-label="Lean Directory home">
      <svg class="mark" viewBox="0 0 48 48" aria-hidden="true"><defs><linearGradient id="qed-g" x1="32" y1="41" x2="43" y2="30" gradientUnits="userSpaceOnUse"><stop offset="0" stop-color="#9945FF"/><stop offset="0.2" stop-color="#8752F3"/><stop offset="0.4" stop-color="#5497D5"/><stop offset="0.6" stop-color="#43B4CA"/><stop offset="0.8" stop-color="#28E0B9"/><stop offset="1" stop-color="#19FB9B"/></linearGradient></defs><path class="b1" pathLength="1" fill="none" stroke="currentColor" stroke-width="4.5" d="M9.25 41V5"/><path class="b2" pathLength="1" fill="none" stroke="currentColor" stroke-width="4.5" d="M7 38.75H25"/><rect class="b3" x="32" y="30" width="11" height="11" fill="url(#qed-g)"/></svg>
    </a>
    <span class="nav-gap"></span>
    <a class="nav-link" href="/studies/">Studies</a>
    <a class="nav-link" href="/">Lean Directory</a>
    <a class="nav-link" href="https://x.com/leandirectory" rel="noopener" aria-label="Lean Directory on X">X<svg class="ic" viewBox="0 0 24 24" aria-hidden="true"><path d="M7 7h10v10"/><path d="M7 17 17 7"/></svg></a>
    <a class="nav-link" href="https://github.com/kaylum54/lean-directory" rel="noopener" aria-label="Lean Directory on GitHub">GitHub<svg class="ic" viewBox="0 0 24 24" aria-hidden="true"><path d="M7 7h10v10"/><path d="M7 17 17 7"/></svg></a>
  </nav>`;

const FOOT = (extra) => `<footer class="foot">
  <p>Lean Directory is independent and not affiliated with the projects studied here, the Lean FRO or the Solana Foundation. ${extra}</p>
</footer>
</body>
</html>
`;

/** A proportion bar: proven, panics, beyond, not run. Widths are percentages of the function count. */
const bar = (c) => {
  let x = 0;
  const rects = ['proven', 'panics', 'beyond', 'not-run'].filter((k) => c[k]).map((k) => {
    const w = (c[k] / c.total) * 100;
    const r = `<rect class="st-${k}" x="${x.toFixed(2)}" width="${w.toFixed(2)}" height="4"/>`;
    x += w;
    return r;
  }).join('');
  return `<svg class="st-bar" viewBox="0 0 100 4" preserveAspectRatio="none" role="img" aria-label="${c.proven} proven, ${c.panics} panic on some input, ${c.beyond + c['not-run']} beyond the prover">${rects}</svg>`;
};

export function indexPage(studies) {
  const rows = studies.map(({ study, history, latest }) => {
    const c = counts(latest.rows);
    const first = counts(history[0].rows);
    const trend = history.length > 1 && first.proven !== c.proven ? `<span class="st-was">was ${first.proven}</span> ` : '';
    const href = study.page ?? `/studies/${study.slug}/`;
    return `      <li><a class="row" href="${esc(href)}"><span class="c-name">${esc(study.program)}</span><span class="c-what">${esc(study.summary)} <span class="st-meta mono">${esc(study.spec)} · ${esc(study.upstream.commit.slice(0, 7))} · ${day(latest.run.date)}</span>${bar(c)}</span><span class="c-num">${trend}<strong>${c.proven}</strong> / ${c.total} proven</span></a></li>`;
  }).join('\n');
  return `${HEAD('Studies: real Solana programs run through lean-solana prove', 'Open-source Solana programs Lean Directory has run its prover on, with every function\'s result, the reason it did not prove, and the receipts.', '/studies/')}
  <div class="hero">
    <h1 class="headline">Studies</h1>
    <p class="lede">Open-source Solana programs we have run <code>lean-solana prove</code> on, at a fixed commit. Each study lists every function's result and why the others did not prove, and keeps the receipts. Independent work: not requested or reviewed by the projects, and not an audit.</p>
  </div>
  <div class="band-rule" aria-hidden="true"></div>
</header>
<main class="main" id="main">
  <section class="sec" aria-labelledby="list-h">
    <div class="sec-head cs-text">
      <h2 class="sec-h" id="list-h">${studies.length} studies</h2>
      <p class="sec-p st-legend"><span><span class="st-key st-proven"></span>Proven</span><span><span class="st-key st-panics"></span>Panics on some input</span><span><span class="st-key st-beyond"></span>Beyond the prover today</span></p>
    </div>
    <ul class="table eps st-list">
${rows}
    </ul>
  </section>
</main>
${FOOT('Each study names the code\'s owner and licence on its own page.')}`;
}

const rowsOf = (rows, cls, slug, run) => rows.filter((r) => r.cls === cls).map((r) => {
  const receipt = run.receiptsKept ? ` <a class="st-receipt" href="/studies/${slug}/receipts/${run.id}/${r.fn.replace(/::/g, '__')}.json">receipt</a>` : '';
  const given = r.assumes ? ` Given ${plural(r.assumes.contracts.length, 'stated contract')} (${r.assumes.contracts.map((c) => `<code>${esc(c)}</code>`).join(', ') || 'none'}) and ${plural(r.assumes.models.length, 'tested model')} (${r.assumes.models.map((m) => `<code>${esc(m.function)}</code> through <code>${esc(m.model)}</code>`).join(', ') || 'none'}), not proven.` : '';
  const what = cls === 'proven' ? `Returns on every input.${given}${r.axioms?.length ? ` Axioms: ${r.axioms.map((a) => `<code>${esc(a)}</code>`).join(', ')}.` : ''}` : esc(r.text);
  const detail = r.reason ? `<details class="st-why"><summary>What the prover was left with</summary><pre class="code-body" tabindex="0">${esc(r.reason)}</pre></details>` : '';
  return `      <li><div class="row"><span class="c-name mono">${wbr(r.fn)}</span><span class="c-what">${what}${receipt}${detail}</span></div></li>`;
}).join('\n');

const group = (title, id, intro, body) => (body ? `  <section class="sec" aria-labelledby="${id}">
    <div class="sec-head cs-text">
      <h2 class="sec-h" id="${id}">${title}</h2>
      <p class="sec-p">${intro}</p>
    </div>
    <ul class="table eps">
${body}
    </ul>
  </section>` : '');

const list = (items) => `<ul>${items.map((i) => `<li>${code(i)}</li>`).join('')}</ul>`;

export function studyPage({ study, history, latest }) {
  const c = counts(latest.rows);
  const run = latest.run;
  const up = study.upstream;
  const tree = `${up.repository}/tree/${up.commit}/${up.path ?? ''}`;
  const hist = history.map(({ run: r, rows }) => {
    const k = counts(rows);
    return `      <li><div class="row"><span class="c-name mono">${esc(r.proverCommit)}</span><span class="c-what">${day(r.date)}, ${esc(r.label)}${r.receiptsKept ? '' : '. Per-function receipts were not kept for this run'}</span><span class="c-num"><strong>${k.proven}</strong> / ${k.total}</span></div></li>`;
  }).join('\n');
  return `${HEAD(study.title, study.summary, `/studies/${study.slug}/`)}
  <div class="hero">
    <h1 class="headline">${esc(study.title)}</h1>
    <p class="lede">Independent work by Lean Directory. It was not requested or reviewed by ${esc(study.program)}, and it is not an audit.</p>
  </div>
  <div class="band-rule" aria-hidden="true"></div>
</header>
<main class="main" id="main">
  <section class="sec" aria-labelledby="res-h">
    <div class="sec-head cs-text">
      <h2 class="sec-h" id="res-h">Result</h2>
      <p class="sec-p"><code>lean-solana prove</code> checked ${c.total} functions from <a href="${esc(tree)}">${esc(study.program)} at commit <code>${esc(up.commit.slice(0, 7))}</code></a> (${esc(up.license)}). On the latest run, <strong>${c.proven} are proven</strong>, ${c.panics} panic on some input and ${c.beyond + c['not-run']} are beyond what the prover can do today.</p>
      <p class="sec-p">${esc(study.specExplained)}</p>
      <p class="sec-p">${bar(c)}</p>
    </div>
    <h3 class="st-h3">By prover version</h3>
    <ul class="table eps st-hist">
${hist}
    </ul>
  </section>
${group('Proven', 'proven-h', 'The Lean kernel checked a theorem for each of these, with no <code>sorry</code>.', rowsOf(latest.rows, 'proven', study.slug, run))}
${group('Panics on some input', 'panics-h', 'Each of these really can panic. The condition is outside the range the program\'s own code passes, so these record what callers rely on rather than bugs.', rowsOf(latest.rows, 'panics', study.slug, run))}
${group('Beyond the prover today', 'beyond-h', 'Not proven, because the automatic proof could not finish. That says nothing either way about the function.', rowsOf(latest.rows, 'beyond', study.slug, run) + rowsOf(latest.rows, 'not-run', study.slug, run))}
  <section class="sec" aria-labelledby="how-h">
    <div class="cs-text">
      <h2 class="sec-h" id="how-h">How the code was prepared</h2>
      <p class="sec-p">${code(study.extraction)}</p>
      <h2 class="sec-h st-gap" id="trust-h">What is trusted</h2>
      ${list(study.trusted)}
      <h2 class="sec-h st-gap" id="not-h">Not covered</h2>
      ${list(study.notCovered)}
      <h2 class="sec-h st-gap" id="repro-h">How to reproduce</h2>
      <p class="sec-p">From a checkout of the Lean Directory repository, with the prove toolchain ready (<code>lean-solana prove doctor</code>):</p>
    </div>
    <div class="code"><pre class="code-body" tabindex="0" aria-label="Command">${esc(study.reproduce)}</pre></div>
  </section>
</main>
${FOOT(`The code studied is ${esc(study.program)}'s, under the ${esc(up.license)} licence.`)}`;
}

export function build({ check = false } = {}) {
  const studies = loadStudies();
  const files = new Map([[join(OUT, 'index.html'), indexPage(studies)]]);
  files.set(join(OUT, 'studies.json'), JSON.stringify(studies.map(({ study, history, latest }) => ({
    slug: study.slug, program: study.program, title: study.title, spec: study.spec, upstream: study.upstream,
    page: `https://lean.directory${study.page ?? `/studies/${study.slug}/`}`, latest: { run: latest.run.id, ...counts(latest.rows) },
    history: history.map(({ run, rows }) => ({ run: run.id, date: run.date, proverCommit: run.proverCommit, proven: counts(rows).proven })),
  })), null, 2) + '\n');
  for (const s of studies) if (!s.study.page) files.set(join(OUT, s.study.slug, 'index.html'), studyPage(s));
  if (check) {
    const stale = [...files].filter(([p, body]) => !existsSync(p) || readFileSync(p, 'utf8').replace(/\r\n/g, '\n') !== body).map(([p]) => p);
    if (stale.length) throw new Error(`study pages are stale, run node scripts/build-studies.mjs:\n${stale.join('\n')}`);
    return studies;
  }
  for (const [p, body] of files) { mkdirSync(resolve(p, '..'), { recursive: true }); writeFileSync(p, body); }
  for (const { study } of studies) {
    const kept = join(SRC, study.slug, 'receipts');
    const dest = join(OUT, study.slug, 'receipts');
    rmSync(dest, { recursive: true, force: true });
    if (existsSync(kept)) cpSync(kept, dest, { recursive: true });
  }
  return studies;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const s = build({ check: process.argv.includes('--check') });
  for (const { study, latest } of s) console.log(`${study.slug}: ${counts(latest.rows).proven}/${latest.rows.length} proven (${latest.run.id})`);
}
