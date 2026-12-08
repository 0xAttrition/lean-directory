import { test } from 'node:test';
import assert from 'node:assert/strict';
import { refreshEntry, reportMarkdown, kindOf, mergeChanges, EXPLAIN } from '../refresh-ecosystem.mjs';

test('every review line maps to a change kind that carries an explanation', () => {
  const lines = ['README changed', 'CHANGELOG changed', 'new tag v0.2.0 (listing pins v0.1.0)', 'licence changed to GPL-3.0, which is not accepted', 'toolchain moved to leanprover/lean4:v4.37.0', 'repository is archived', 'repository is gone, private or renamed'];
  const kinds = lines.map(kindOf);
  assert.deepEqual(kinds, ['readme', 'changelog', 'tag', 'licence', 'toolchain', 'archived', 'missing']);
  for (const k of kinds) assert.ok(EXPLAIN[k].what && EXPLAIN[k].check, k);
});

test('merging keeps reviewed items and adds only new ones', () => {
  const old = [{ id: 'a:readme:1', status: 'reviewed' }];
  const merged = mergeChanges(old, [{ id: 'a:readme:1', status: 'open' }, { id: 'a:readme:2', status: 'open' }]);
  assert.deepEqual(merged.map((c) => [c.id, c.status]), [['a:readme:1', 'reviewed'], ['a:readme:2', 'open']]);
});

const entry = () => ({
  slug: 't', version: 'v0.1.0', license: 'MIT',
  repository: { url: 'https://github.com/o/t', owner: 'o', repo: 't', defaultBranch: 'main' },
  github: { stars: 1, language: 'Lean', pushedAt: '2026-12-01T00:00:00Z', indexedAt: '2026-12-01T00:00:00Z' },
  lean: { toolchain: 'leanprover/lean4:v4.36.0' },
  summary: 'kept',
});
const remote = { stars: 1, language: 'Lean', pushedAt: '2026-12-01T00:00:00Z', license: 'MIT', toolchain: 'leanprover/lean4:v4.36.0', readmeSha: 'r1', changelogSha: 'c1', latestTag: 'v0.1.0' };
const watched = { readmeSha: 'r1', changelogSha: 'c1', latestTag: 'v0.1.0' };
const NOW = '2026-12-06T00:00:00Z';

test('no change: nothing written, indexedAt kept', () => {
  const out = refreshEntry(entry(), remote, watched, NOW);
  assert.deepEqual(out.entry, entry());
  assert.deepEqual([out.facts, out.review], [[], []]);
});

test('facts update in place and stamp indexedAt; summary is never touched', () => {
  const out = refreshEntry(entry(), { ...remote, stars: 9, pushedAt: '2026-12-05T00:00:00Z' }, watched, NOW);
  assert.equal(out.entry.github.stars, 9);
  assert.equal(out.entry.github.pushedAt, '2026-12-05T00:00:00Z');
  assert.equal(out.entry.github.indexedAt, NOW);
  assert.equal(out.entry.summary, 'kept');
  assert.equal(out.facts.length, 2);
});

test('README, CHANGELOG and a new tag ask for review', () => {
  const out = refreshEntry(entry(), { ...remote, readmeSha: 'r2', changelogSha: 'c2', latestTag: 'v0.2.0' }, watched, NOW);
  assert.deepEqual(out.review, ['new tag v0.2.0 (listing pins v0.1.0)', 'CHANGELOG changed', 'README changed']);
  assert.equal(out.entry.version, 'v0.1.0');
  assert.equal(out.watch.latestTag, 'v0.2.0');
});

test('a new tag is not news for a listing that tracks a branch', () => {
  const e = { ...entry(), version: 'main' };
  const out = refreshEntry(e, { ...remote, latestTag: 'nightly-2026.12.06' }, watched, NOW);
  assert.deepEqual(out.review, []);
  assert.equal(out.watch.latestTag, 'nightly-2026.12.06');
});

test('first sighting records a baseline without asking', () => {
  const out = refreshEntry(entry(), remote, undefined, NOW);
  assert.deepEqual(out.review, []);
  assert.deepEqual(out.watch, watched);
});

test('an unaccepted licence is reported, not written', () => {
  const out = refreshEntry(entry(), { ...remote, license: 'GPL-3.0' }, watched, NOW);
  assert.equal(out.entry.license, 'MIT');
  assert.match(out.review[0], /GPL-3.0/);
});

test('a toolchain move is written and flagged', () => {
  const out = refreshEntry(entry(), { ...remote, toolchain: 'leanprover/lean4:v4.37.0' }, watched, NOW);
  assert.equal(out.entry.lean.toolchain, 'leanprover/lean4:v4.37.0');
  assert.match(out.review[0], /v4.37.0/);
});

test('a custom toolchain label is left alone', () => {
  const e = { ...entry(), lean: { toolchain: 'custom-stage1' } };
  const out = refreshEntry(e, { ...remote, toolchain: 'build/release/stage1' }, watched, NOW);
  assert.equal(out.entry.lean.toolchain, 'custom-stage1');
  assert.deepEqual(out.review, []);
});

test('a missing repository keeps the entry and asks for review', () => {
  const out = refreshEntry(entry(), { missing: true }, watched, NOW);
  assert.deepEqual(out.entry, entry());
  assert.match(out.review[0], /gone/);
});

test('report lists review items before facts', () => {
  const md = reportMarkdown([{ slug: 'a', url: 'u', facts: ['stars: 1 -> 2'], review: ['README changed'] }]);
  assert.ok(md.indexOf('Needs a person') < md.indexOf('Facts updated'));
  assert.match(reportMarkdown([{ slug: 'a', url: 'u', facts: [], review: [] }]), /No changes/);
});

test('a listing whose version moved past our kernel check asks for a re-check of the new commit', () => {
  const A = 'a'.repeat(40);
  const B = 'b'.repeat(40);
  const kc = { commit: A, theorems: 3, ok: true };
  assert.equal(refreshEntry(entry(), { ...remote, headSha: A }, watched, NOW, kc).recheck, null);
  const moved = refreshEntry(entry(), { ...remote, headSha: B }, watched, NOW, kc);
  assert.equal(moved.recheck, B);
  assert.match(moved.review.join(), /upstream moved: v0\.1\.0 is now bbbbbbb, our kernel check was at aaaaaaa/);
  assert.equal(kindOf(moved.review[0]), 'recheck');
  assert.ok(EXPLAIN.recheck.what && EXPLAIN.recheck.check);
  assert.equal(moved.byHand, false);
  // Checked off GitHub (run: null): flagged for a by-hand re-check, never queued on the runner.
  const big = refreshEntry(entry(), { ...remote, headSha: B }, watched, NOW, { ...kc, run: null });
  assert.equal(big.byHand, true);
  assert.match(big.review.join(), /re-check by hand/);
  assert.equal(kindOf(big.review[0]), 'recheck');
  // No kernel check of our own: nothing to re-check.
  assert.equal(refreshEntry(entry(), { ...remote, headSha: B }, watched, NOW).recheck, null);
});
