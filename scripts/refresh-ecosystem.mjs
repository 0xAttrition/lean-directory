// Daily refresh of registry/ecosystem.json from the GitHub API.
// Facts (stars, pushedAt, language, licence, toolchain) are updated in place.
// Changes a person must read (README, CHANGELOG, a new tag) are reported, never written into summaries.
// Usage: node scripts/refresh-ecosystem.mjs [--write] [--report <file.md>]   (GITHUB_TOKEN optional, raises the rate limit)
import { existsSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const ROOT = resolve(import.meta.dirname, '..');
const ECOSYSTEM = join(ROOT, 'registry', 'ecosystem.json');
const WATCH = join(ROOT, 'registry', 'ecosystem-watch.json');
// Private: the ops view reads it; ops/ is never copied to the public mirror.
const CHANGES = join(ROOT, 'ops', 'changes.json');
const KERNEL_CHECKS = join(ROOT, 'registry', 'kernel-checks.json');
const ACCEPTED_LICENCES = new Set(['MIT', 'Apache-2.0', 'BSD-3-Clause']);

/** Pure: apply one repo's remote state to its entry and watch record. */
export function refreshEntry(entry, remote, watched = {}, now = new Date().toISOString(), kernelCheck = null) {
  const next = structuredClone(entry);
  const facts = [];
  const review = [];
  const set = (obj, key, value, label) => {
    if (value === undefined || value === null || obj[key] === value) return;
    facts.push(`${label}: ${obj[key]} -> ${value}`);
    obj[key] = value;
  };

  if (remote.missing) {
    review.push('repository is gone, private or renamed');
    return { entry: next, watch: watched, facts, review };
  }
  if (remote.archived) review.push('repository is archived');
  set(next.github, 'stars', remote.stars, 'stars');
  set(next.github, 'pushedAt', remote.pushedAt, 'pushedAt');
  set(next.github, 'language', remote.language, 'language');
  if (remote.license && remote.license !== next.license) {
    if (ACCEPTED_LICENCES.has(remote.license)) set(next, 'license', remote.license, 'licence');
    else review.push(`licence changed to ${remote.license}, which is not accepted`);
  }
  if (remote.toolchain && remote.toolchain !== next.lean.toolchain) {
    // A custom toolchain (a local build path) keeps its hand-written label.
    if (/^leanprover\/lean4:/.test(remote.toolchain)) set(next.lean, 'toolchain', remote.toolchain, 'toolchain');
    if (/^leanprover\/lean4:/.test(remote.toolchain) || /^leanprover\/lean4:/.test(next.lean.toolchain)) review.push(`toolchain moved to ${remote.toolchain}`);
  }
  if (facts.length) next.github.indexedAt = now;

  // Our kernel check is of one commit. When the listed version now points elsewhere, the new commit needs a re-check.
  const recheck = kernelCheck && remote.headSha && remote.headSha !== kernelCheck.commit ? remote.headSha : null;
  // run: null means we checked it off GitHub (the free runner runs out of memory): re-check by hand, never queue a run that cannot pass.
  const byHand = Boolean(recheck) && kernelCheck.run === null;
  if (recheck) review.push(`upstream moved: ${entry.version} is now ${recheck.slice(0, 7)}, our kernel check was at ${kernelCheck.commit.slice(0, 7)}${byHand ? ' (checked off GitHub: re-check by hand on a high-RAM runtime)' : ''}`);

  const watch = { readmeSha: remote.readmeSha ?? null, changelogSha: remote.changelogSha ?? null, latestTag: remote.latestTag ?? null };
  // First sighting records a baseline and asks nothing.
  if (Object.keys(watched).length) {
    // A listing that tracks a branch is not out of date when a tag appears (Aeneas tags a nightly every day).
    const pinsTag = entry.version !== entry.repository?.defaultBranch && !['main', 'master'].includes(entry.version);
    if (pinsTag && watch.latestTag && watch.latestTag !== watched.latestTag) review.push(`new tag ${watch.latestTag} (listing pins ${entry.version})`);
    if (watch.changelogSha !== watched.changelogSha) review.push('CHANGELOG changed');
    if (watch.readmeSha !== watched.readmeSha) review.push('README changed');
  }
  return { entry: next, watch, facts, review, recheck, byHand };
}

async function gh(path, token) {
  const res = await fetch(`https://api.github.com/${path}`, {
    headers: { accept: 'application/vnd.github+json', 'user-agent': 'lean-directory-refresh', ...(token ? { authorization: `Bearer ${token}` } : {}) },
  });
  if (res.status === 404) return null;
  if (!res.ok) throw new Error(`GitHub ${res.status} on ${path}`);
  return res.json();
}

export async function fetchRemote({ owner, repo, defaultBranch }, token, version) {
  const r = await gh(`repos/${owner}/${repo}`, token);
  if (!r) return { missing: true };
  const ref = r.default_branch || defaultBranch;
  const file = (name) => gh(`repos/${owner}/${repo}/contents/${name}?ref=${ref}`, token);
  const [toolchain, readme, changelog, tags, head] = await Promise.all([file('lean-toolchain'), gh(`repos/${owner}/${repo}/readme`, token), file('CHANGELOG.md'), gh(`repos/${owner}/${repo}/tags?per_page=1`, token), version ? gh(`repos/${owner}/${repo}/commits/${encodeURIComponent(version)}`, token) : null]);
  return {
    stars: r.stargazers_count,
    pushedAt: r.pushed_at?.replace(/\.\d+Z$/, 'Z'),
    language: r.language ?? undefined,
    archived: r.archived,
    license: r.license?.spdx_id && r.license.spdx_id !== 'NOASSERTION' ? r.license.spdx_id : undefined,
    toolchain: toolchain?.content ? Buffer.from(toolchain.content, 'base64').toString('utf8').trim() : undefined,
    readmeSha: readme?.sha,
    changelogSha: changelog?.sha,
    latestTag: tags?.[0]?.name,
    headSha: head?.sha,
  };
}

export function reportMarkdown(results) {
  const lines = ['# Ecosystem refresh', ''];
  const reviews = results.filter((r) => r.review.length);
  if (reviews.length) {
    lines.push('## Needs a person to read', '');
    for (const r of reviews) lines.push(`- **${r.slug}** (${r.url}): ${r.review.join('; ')}`);
    lines.push('', 'Read the repository and edit the summary, useCase, install and version by hand if they no longer match.', '');
  }
  const facts = results.filter((r) => r.facts.length);
  if (facts.length) {
    lines.push('## Facts updated', '');
    for (const r of facts) lines.push(`- ${r.slug}: ${r.facts.join(', ')}`);
  }
  if (!reviews.length && !facts.length) lines.push('No changes.');
  return lines.join('\n') + '\n';
}

// Shown beside each change in the ops view, so the reviewer knows what it is and what to do.
export const EXPLAIN = {
  readme: { what: 'The tool\'s README changed. The README is where a project says what it does and how to install it, so our summary, use case or install line may now be out of date.', check: 'Read the diff below. If it changes what the tool does, which version to use or how to install it, edit the listing. If it is wording, CI or links only, mark it reviewed.' },
  changelog: { what: 'The tool\'s CHANGELOG changed, which usually means a new release or a correction to an earlier one.', check: 'Read the new entries. A new version, a breaking change or a corrected claim usually means the listing\'s version, install line or use case needs editing.' },
  tag: { what: 'The project cut a new version tag, and our listing pins an older one.', check: 'Read the release notes. If the new version is stable, move the listing\'s version and install line to it.' },
  licence: { what: 'The project changed its licence to one Lean Directory does not accept (MIT, Apache-2.0 or BSD-3-Clause only).', check: 'Confirm on GitHub. If it stands, the tool has to come off the directory.' },
  toolchain: { what: 'The project moved to a different Lean version. The listing\'s toolchain was updated automatically.', check: 'Check the install line still works with that Lean version and whether the summary names a version.' },
  archived: { what: 'The repository was archived, so it gets no more updates.', check: 'Decide whether to keep listing it, with a note, or remove it.' },
  recheck: { what: 'The commit the listing points at moved since our kernel check, so the check on lean.directory is of an older commit. The daily Re-check listings job queues a Verify listing run at the new commit on the public repo.', check: 'Open the Verify listing run. If it passed, record it with node scripts/audit-listing.mjs record <run id>. If it failed, read why and fix or pin the listing.' },
  missing: { what: 'The repository could not be found: deleted, made private or renamed.', check: 'Look for a new location. If it is gone, remove the listing.' },
};
export const kindOf = (line) => (/^README/.test(line) ? 'readme' : /^CHANGELOG/.test(line) ? 'changelog' : /^new tag/.test(line) ? 'tag' : /^upstream moved/.test(line) ? 'recheck' : /licence/.test(line) ? 'licence' : /toolchain/.test(line) ? 'toolchain' : /archived/.test(line) ? 'archived' : 'missing');

/** Pure: add new change items, keep every existing item and its review status. */
export function mergeChanges(existing, fresh) {
  const seen = new Set(existing.map((c) => c.id));
  return [...existing, ...fresh.filter((c) => !seen.has(c.id))];
}

async function fileCommits({ owner, repo }, file, since, token) {
  const list = (await gh(`repos/${owner}/${repo}/commits?path=${file}&per_page=5${since ? `&since=${since}` : ''}`, token)) ?? [];
  const out = [];
  for (const c of list) {
    const full = await gh(`repos/${owner}/${repo}/commits/${c.sha}`, token);
    const patch = full?.files?.find((f) => f.filename === file)?.patch ?? '';
    out.push({ sha: c.sha, date: c.commit.author.date, message: c.commit.message.split('\n')[0], url: c.html_url, patch: patch.split('\n').slice(0, 80).join('\n') });
  }
  return out;
}

async function main() {
  const write = process.argv.includes('--write');
  const reportAt = process.argv.indexOf('--report');
  const token = process.env.GITHUB_TOKEN;
  const now = new Date().toISOString();
  const entries = JSON.parse(readFileSync(ECOSYSTEM, 'utf8'));
  const watchAll = existsSync(WATCH) ? JSON.parse(readFileSync(WATCH, 'utf8')) : {};
  const checks = existsSync(KERNEL_CHECKS) ? JSON.parse(readFileSync(KERNEL_CHECKS, 'utf8')) : {};
  const rechecks = [];
  const recheckAt = process.argv.indexOf('--recheck');
  const results = [];
  const fresh = [];
  for (let i = 0; i < entries.length; i++) {
    const e = entries[i];
    const before = watchAll[e.slug] ?? {};
    const out = refreshEntry(e, await fetchRemote(e.repository, token, e.version), before, now, checks[e.slug]);
    if (out.recheck && !out.byHand) rechecks.push({ slug: e.slug, repo: `${e.repository.owner}/${e.repository.repo}`, ref: out.recheck, subdir: e.install?.lakeRequire?.match(/^subDir = "([^"]*)"/m)?.[1] ?? '' });
    entries[i] = out.entry;
    watchAll[e.slug] = { ...out.watch, checkedAt: now };
    results.push({ slug: e.slug, url: e.repository.url, facts: out.facts, review: out.review });
    for (const line of out.review) {
      const kind = kindOf(line);
      const file = { readme: 'README.md', changelog: 'CHANGELOG.md' }[kind];
      const marker = { readme: out.watch.readmeSha, changelog: out.watch.changelogSha, tag: out.watch.latestTag, recheck: out.recheck }[kind] ?? line;
      fresh.push({
        id: `${e.slug}:${kind}:${marker}`, slug: e.slug, repoUrl: e.repository.url, kind, line, detectedAt: now, status: 'open',
        ...EXPLAIN[kind],
        commits: file ? await fileCommits(e.repository, file, before.checkedAt ?? e.github.indexedAt, token) : [],
        listing: { version: e.version, summary: e.summary, useCase: e.solana?.useCase, install: e.install },
      });
    }
  }
  const md = reportMarkdown(results);
  process.stdout.write(md);
  if (reportAt > 0) writeFileSync(process.argv[reportAt + 1], md);
  // One line per re-check for the workflow to dispatch: slug repo ref subdir.
  if (recheckAt > 0) writeFileSync(process.argv[recheckAt + 1], rechecks.map((r) => [r.slug, r.repo, r.ref, r.subdir].join(' ')).join('\n') + (rechecks.length ? '\n' : ''));
  if (write) {
    writeFileSync(ECOSYSTEM, JSON.stringify(entries, null, 2) + '\n');
    writeFileSync(WATCH, JSON.stringify(watchAll, null, 2) + '\n');
    const existing = existsSync(CHANGES) ? JSON.parse(readFileSync(CHANGES, 'utf8')) : [];
    mkdirSync(dirname(CHANGES), { recursive: true });
    writeFileSync(CHANGES, JSON.stringify(mergeChanges(existing, fresh), null, 2) + '\n');
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main().catch((err) => { console.error(err.message); process.exit(1); });
