import test from 'node:test';
import assert from 'node:assert/strict';
import worker from '../src/worker.mjs';
import { STATEMENTS } from '../src/statements-page.mjs';

const get = (path) => worker.fetch(new Request(`https://lean.directory${path}`), {});
const LEVELS = Object.values(STATEMENTS.levels);

test('every statement has a source, evidence, a known level and status, and a pinned program', () => {
  const ids = new Set(STATEMENTS.programs.map((p) => p.id));
  for (const p of STATEMENTS.programs) assert.match(p.elfSha256, /^[0-9a-f]{64}$/, p.id);
  for (const s of STATEMENTS.statements) {
    assert.ok(s.source?.trim(), s.id);
    assert.ok(s.evidence.length > 0, s.id);
    assert.ok(ids.has(s.program), s.id);
    assert.ok(LEVELS.includes(s.level), s.id);
    assert.ok(['reviewed', 'review pending'].includes(s.status), s.id);
  }
  assert.equal(new Set(STATEMENTS.statements.map((s) => s.id)).size, STATEMENTS.statements.length);
});

test('every model-level statement has an open entry to prove it on the deployed bytes', () => {
  const open = STATEMENTS.statements.filter((s) => s.level === STATEMENTS.levels.open && s.lean).map((s) => s.lean.name);
  for (const s of STATEMENTS.statements.filter((x) => x.level === STATEMENTS.levels.proved)) assert.ok(open.includes(s.lean.name), s.id);
});

test('copy avoids claims the evidence does not support', () => {
  const text = JSON.stringify(STATEMENTS);
  assert.ok(!/\u2014|\b(verified|secure|audited|official|endorsed|token|coin)\b/i.test(text));
});

test('/statements renders every statement with an X card', async () => {
  const res = await get('/statements');
  assert.equal(res.status, 200);
  assert.match(res.headers.get('content-security-policy'), /default-src 'self'/);
  const html = await res.text();
  assert.match(html, /twitter:card/);
  for (const s of STATEMENTS.statements) assert.ok(html.includes(`id="${s.id}"`), s.id);
  assert.ok(!/>(undefined|NaN|null)<|"(undefined|NaN)"/.test(html));
});

test('/v1/statements returns the JSON; an unknown path is 404', async () => {
  const res = await get('/v1/statements');
  assert.equal(res.status, 200);
  const body = await res.json();
  assert.equal(body.statements.length, STATEMENTS.statements.length);
  assert.equal((await get('/statements/nope')).status, 404);
  assert.equal((await get('/v1/statements/nope')).status, 404);
});
