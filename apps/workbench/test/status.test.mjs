import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import { existsSync, readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { STATUS_CHECKS, SKEW_MS, RAW_CACHE_MS, evaluateCheck, evaluateStatus, rollup, fetchObservations, loadObservations } from '../src/status.mjs';
import worker, { handleApiRequest, isRateLimited } from '../src/worker.mjs';
import { statusLine, elapsedSince } from '../public/status-line.js';

const ROOT = resolve(import.meta.dirname, '..');
const NOW = Date.parse('2026-12-04T12:00:00.000Z');
const MIN = 60_000;
const KEYS = STATUS_CHECKS.map((c) => c.key);
const TEN = STATUS_CHECKS.find((c) => c.key === 'site');
const PROGRAM = STATUS_CHECKS.find((c) => c.key === 'program');
const iso = (msAgo, now = NOW) => new Date(now - msAgo).toISOString();
const obs = (msAgo, over = {}) => ({ lastCheckedAt: iso(msAgo), lastGoodAt: iso(msAgo), fails: 0, ...over });
const allObs = (msAgo = 5 * MIN, over = {}) => Object.fromEntries(KEYS.map((k) => [k, obs(msAgo, over)]));
const stateOf = (o, def = TEN, now = NOW) => evaluateCheck(o, def, now).state;

// A Cache API double: no expiry of its own, so the code's fetchedAt check is what is tested.
function fakeCache() {
  const m = new Map();
  return {
    m,
    match: async (req) => m.get(req.url)?.clone(),
    put: async (req, res) => { m.set(req.url, res); },
  };
}
const jsonSource = (body, { status = 200, calls = [] } = {}) => async (url) => {
  calls.push(url);
  return new Response(typeof body === 'string' ? body : JSON.stringify(body), { status });
};

describe('state table, one check (total: every input is up, down or stale)', () => {
  it('up only when fresh, fails 0 and the last good check is the last check', () => {
    assert.equal(stateOf(obs(5 * MIN)), 'up');
  });

  it('down when fresh and the last check failed, including the first failure the monitor still calls healthy', () => {
    assert.equal(stateOf(obs(5 * MIN, { fails: 1, lastGoodAt: iso(15 * MIN) })), 'down');
    assert.equal(stateOf(obs(5 * MIN, { fails: 1 })), 'down'); // inconsistent: fails with matching timestamps
    assert.equal(stateOf(obs(5 * MIN, { fails: 0, lastGoodAt: iso(15 * MIN) })), 'down'); // fails 0 but no success this run
    assert.equal(stateOf(obs(5 * MIN, { fails: 0, lastGoodAt: iso(-1) })), 'down'); // good after checked
    assert.equal(stateOf(obs(5 * MIN, { fails: 7, lastGoodAt: iso(70 * MIN) })), 'down');
  });

  it('10 minute checks go stale 1 ms after 25 minutes', () => {
    assert.equal(stateOf(obs(25 * MIN)), 'up');
    assert.equal(stateOf(obs(25 * MIN + 1)), 'stale');
    assert.equal(stateOf(obs(25 * MIN, { fails: 2, lastGoodAt: iso(45 * MIN) })), 'down');
    assert.equal(stateOf(obs(25 * MIN + 1, { fails: 2, lastGoodAt: iso(45 * MIN) })), 'stale');
  });

  it('the program check gets 65 minutes, and its window is ours, not the source\'s', () => {
    assert.equal(stateOf(obs(65 * MIN), PROGRAM), 'up');
    assert.equal(stateOf(obs(65 * MIN + 1), PROGRAM), 'stale');
    assert.equal(stateOf(obs(26 * MIN, { everyMinutes: 1000, staleAfterMinutes: 1000 })), 'stale');
  });

  it('future timestamps: up to 2 minutes of skew is fresh, beyond it and far future are stale', () => {
    assert.equal(stateOf(obs(-SKEW_MS)), 'up');
    assert.equal(stateOf(obs(-SKEW_MS - 1)), 'stale');
    assert.equal(stateOf(obs(0, { lastCheckedAt: '2100-01-01T00:00:00.000Z', lastGoodAt: '2100-01-01T00:00:00.000Z' })), 'stale');
  });

  it('missing or malformed fields are stale, and missing fails is never read as 0', () => {
    const good = obs(5 * MIN);
    const bad = [
      undefined, null, 'up', [], {},
      { lastCheckedAt: good.lastCheckedAt, lastGoodAt: good.lastGoodAt }, // fails missing
      { ...good, fails: null }, { ...good, fails: '0' }, { ...good, fails: -1 }, { ...good, fails: 0.5 }, { ...good, fails: Infinity },
      { ...good, lastCheckedAt: null }, { ...good, lastCheckedAt: 'yesterday' }, { ...good, lastCheckedAt: NOW - 5 * MIN },
      { ...good, lastGoodAt: null }, { ...good, lastGoodAt: undefined }, { ...good, lastGoodAt: 'not a date' },
    ];
    for (const o of bad) assert.equal(stateOf(o), 'stale', JSON.stringify(o));
  });

  it('normalises timestamps and never echoes a source string', () => {
    const c = evaluateCheck({ lastCheckedAt: '2026-12-04T11:55:00Z', lastGoodAt: '2026-12-04T11:55:00Z', fails: 0 }, TEN, NOW);
    assert.deepEqual(c, { key: 'site', label: 'Site', state: 'up', staleAfterMinutes: 25, lastCheckedAt: '2026-12-04T11:55:00.000Z', lastGoodAt: '2026-12-04T11:55:00.000Z' });
    assert.equal(evaluateCheck({ lastCheckedAt: 'junk' }, TEN, NOW).lastCheckedAt, null);
  });
});

describe('rollup', () => {
  it('up all up, down all down, degraded any down, otherwise stale', () => {
    assert.equal(rollup(Array(6).fill('up')), 'up');
    assert.equal(rollup(Array(6).fill('down')), 'down');
    assert.equal(rollup(['up', 'up', 'down', 'up', 'up', 'up']), 'degraded');
    assert.equal(rollup(['down', 'stale', 'stale', 'stale', 'stale', 'stale']), 'degraded');
    assert.equal(rollup(['down', 'down', 'down', 'down', 'down', 'stale']), 'degraded');
    assert.equal(rollup(['up', 'up', 'up', 'up', 'up', 'stale']), 'stale');
    assert.equal(rollup(Array(6).fill('stale')), 'stale');
  });

  it('evaluateStatus: six checks in order, unknown rows dropped, exact contract keys', () => {
    const body = evaluateStatus({ ...allObs(), box: obs(1 * MIN), 'other-row': obs(1 * MIN) }, 'ok', NOW);
    assert.deepEqual(Object.keys(body), ['ok', 'apiVersion', 'overall', 'evaluatedAt', 'source', 'checks']);
    assert.deepEqual(body.source, { kind: 'external-monitor', status: 'ok' });
    assert.equal(body.overall, 'up');
    assert.deepEqual(body.checks.map((c) => c.key), ['site', 'registry', 'mint', 'program', 'mcp', 'firewall']);
    for (const c of body.checks) assert.deepEqual(Object.keys(c), ['key', 'label', 'state', 'staleAfterMinutes', 'lastCheckedAt', 'lastGoodAt']);
    assert.doesNotMatch(JSON.stringify(body), /other-row|"box"/);
  });

  it('a missing row is stale and holds the rollup at stale; all down is down; a source failure is all stale', () => {
    const { mint, ...five } = allObs();
    assert.equal(evaluateStatus(five, 'ok', NOW).overall, 'stale');
    assert.equal(evaluateStatus(five, 'ok', NOW).checks[2].state, 'stale');
    assert.equal(evaluateStatus(allObs(5 * MIN, { fails: 3, lastGoodAt: iso(60 * MIN) }), 'ok', NOW).overall, 'down');
    const failed = evaluateStatus(null, 'unavailable', NOW);
    assert.equal(failed.overall, 'stale');
    assert.ok(failed.checks.every((c) => c.state === 'stale' && c.lastCheckedAt === null));
  });
});

describe('fetchObservations: STATUS_SOURCE_URL only, never throws', () => {
  it('unset is unconfigured, with no fetch', async () => {
    const never = () => assert.fail('fetched');
    assert.deepEqual(await fetchObservations({}, { fetchImpl: never }), { status: 'unconfigured', observations: null });
    assert.deepEqual(await fetchObservations({ STATUS_SOURCE_URL: '' }, { fetchImpl: never }), { status: 'unconfigured', observations: null });
    assert.deepEqual(await fetchObservations({ STATUS_SOURCE: { fetch: never } }, { fetchImpl: never }), { status: 'unconfigured', observations: null });
  });

  it('reads the URL', async () => {
    const calls = [];
    const got = await fetchObservations({ STATUS_SOURCE_URL: 'https://monitor.test/status' }, { fetchImpl: jsonSource(allObs(), { calls }) });
    assert.equal(got.status, 'ok');
    assert.deepEqual(Object.keys(got.observations), KEYS);
    assert.deepEqual(calls, ['https://monitor.test/status']);
  });

  it('non-200, bad JSON, non-object JSON, oversized bodies and throws are unavailable', async () => {
    const url = { STATUS_SOURCE_URL: 'https://monitor.test/status' };
    const cases = [
      jsonSource(allObs(), { status: 500 }),
      jsonSource(allObs(), { status: 404 }),
      jsonSource('<html>login</html>'),
      jsonSource('[]'),
      jsonSource('null'),
      jsonSource('"text"'),
      jsonSource(JSON.stringify({ ...allObs(), pad: 'x'.repeat(20_000) })),
      async () => { throw new TypeError('network'); },
      async () => null,
    ];
    for (const fetchImpl of cases) assert.deepEqual(await fetchObservations(url, { fetchImpl }), { status: 'unavailable', observations: null });
    const syncThrow = () => { throw new Error('bad url'); };
    assert.equal((await fetchObservations(url, { fetchImpl: syncThrow })).status, 'unavailable');
    assert.equal(evaluateStatus(null, 'unavailable', NOW).overall, 'stale');
  });

  it('a repeated key is ambiguous and reads as missing', async () => {
    const good = JSON.stringify(obs(5 * MIN));
    const down = JSON.stringify(obs(5 * MIN, { fails: 2, lastGoodAt: iso(40 * MIN) }));
    const text = `{${KEYS.map((k) => `"${k}":${good}`).join(',')},"mint":${down}}`;
    const got = await fetchObservations({ STATUS_SOURCE_URL: 'https://monitor.test/s' }, { fetchImpl: jsonSource(text) });
    assert.equal(got.status, 'ok');
    const body = evaluateStatus(got.observations, got.status, NOW);
    assert.equal(body.checks.find((c) => c.key === 'mint').state, 'stale');
    assert.equal(body.overall, 'stale');
  });

  it('a repeated key spelled with a JSON escape is caught too', async () => {
    const good = JSON.stringify(obs(5 * MIN));
    const down = JSON.stringify(obs(5 * MIN, { fails: 2, lastGoodAt: iso(40 * MIN) }));
    const text = `{${KEYS.map((k) => `"${k}":${k === 'mint' ? down : good}`).join(',')},"m\\u0069nt":${good}}`;
    const got = await fetchObservations({ STATUS_SOURCE_URL: 'https://monitor.test/s' }, { fetchImpl: jsonSource(text) });
    assert.equal(evaluateStatus(got.observations, got.status, NOW).checks.find((c) => c.key === 'mint').state, 'stale');
  });

  it('only HTTP 200 counts as an answer: other 2xx codes read as unavailable', async () => {
    for (const status of [201, 202, 204, 206]) {
      const got = await fetchObservations({ STATUS_SOURCE_URL: 'https://monitor.test/s' }, { fetchImpl: jsonSource(allObs(), { status }) });
      assert.equal(got.status, 'unavailable', String(status));
    }
  });
});

describe('raw observation cache: at most 60 s, re-evaluated every request', () => {
  const env = { STATUS_SOURCE_URL: 'https://monitor.test/status' };

  it('serves a hit for 60 s, refetches after, and never caches a failure', async () => {
    const cache = fakeCache();
    const calls = [];
    const fetchImpl = jsonSource(allObs(), { calls });
    await loadObservations(env, { cache, fetchImpl, now: NOW });
    await loadObservations(env, { cache, fetchImpl, now: NOW + RAW_CACHE_MS });
    assert.equal(calls.length, 1);
    await loadObservations(env, { cache, fetchImpl, now: NOW + RAW_CACHE_MS + 1 });
    assert.equal(calls.length, 2);

    const empty = fakeCache();
    await loadObservations(env, { cache: empty, fetchImpl: jsonSource('', { status: 503 }), now: NOW });
    assert.equal(empty.m.size, 0);
  });

  it('a cached entry crossing a check\'s deadline turns that check stale while the entry is still valid', async () => {
    const cache = fakeCache();
    const calls = [];
    const fetchImpl = jsonSource(allObs(24.5 * MIN), { calls });
    const first = await handleApiRequest(new Request('https://lean.directory/v1/status'), env, { cache, fetchImpl, now: NOW });
    assert.equal((await first.json()).overall, 'up');
    const later = await handleApiRequest(new Request('https://lean.directory/v1/status'), env, { cache, fetchImpl, now: NOW + 45_000 });
    const body = await later.json();
    assert.equal(calls.length, 1, 'served from the cache');
    assert.equal(body.overall, 'stale');
    assert.equal(body.checks.find((c) => c.key === 'site').state, 'stale');
    assert.equal(body.checks.find((c) => c.key === 'program').state, 'up');
  });

  it('a cache entry from the future is not trusted', async () => {
    const cache = fakeCache();
    const calls = [];
    const fetchImpl = jsonSource(allObs(), { calls });
    await loadObservations(env, { cache, fetchImpl, now: NOW + 10 * MIN });
    await loadObservations(env, { cache, fetchImpl, now: NOW });
    assert.equal(calls.length, 2);
  });
});

describe('GET /v1/status route', () => {
  it('answers 200 with no-store, and never echoes the source URL', async () => {
    const env = { STATUS_SOURCE_URL: 'https://secret-host.test/private/path?k=v' };
    const res = await handleApiRequest(new Request('https://lean.directory/v1/status'), env, { cache: fakeCache(), fetchImpl: jsonSource(allObs()), now: NOW });
    assert.equal(res.status, 200);
    assert.equal(res.headers.get('cache-control'), 'no-store');
    const text = await res.text();
    assert.doesNotMatch(text, /secret-host|private\/path/);
    assert.equal(JSON.parse(text).overall, 'up');
  });

  it('unconfigured is 200 stale; POST is 405', async () => {
    const res = await handleApiRequest(new Request('https://lean.directory/v1/status'), {}, { cache: fakeCache(), now: NOW });
    const body = await res.json();
    assert.equal(res.status, 200);
    assert.equal(body.overall, 'stale');
    assert.equal(body.source.status, 'unconfigured');
    const post = await handleApiRequest(new Request('https://lean.directory/v1/status', { method: 'POST', body: '{}' }), {}, { cache: fakeCache() });
    assert.equal(post.status, 405);
  });

  it('is not rate limited: the limiter is never consulted', async () => {
    assert.equal(isRateLimited('GET', '/v1/status'), false);
    const env = { RATE_LIMITER: { limit: async () => assert.fail('limiter consulted') } };
    const res = await worker.fetch(new Request('https://lean.directory/v1/status'), env);
    assert.equal((await res.json()).source.status, 'unconfigured');
  });
});

describe('footer line in the browser (fake clock)', () => {
  const T0 = Date.parse('2026-12-04T12:00:30.000Z'); // the browser's clock when the body arrived
  const body = (over = {}) => evaluateStatus(allObs(20 * MIN, over), 'ok', NOW);

  it('up, then stale on its own once the window passes with no refresh', () => {
    assert.deepEqual(statusLine(body(), T0, T0), { state: 'up', text: 'All 6 live checks passing. Last check 20 min ago.' });
    assert.equal(statusLine(body(), T0, T0 + 5 * MIN).state, 'up');
    const expired = statusLine(body(), T0, T0 + 5 * MIN + 1);
    assert.equal(expired.state, 'stale');
    assert.equal(expired.text, '1 of 6 live checks passing. Overdue: Site, Registry, Mint lookup, MCP, Firewall. Last check 25 min ago.');
    assert.equal(statusLine(body(), T0, T0 + 46 * MIN).text, 'Live checks: no recent report from the external monitor.');
  });

  it('elapsed time takes the larger of the wall and monotonic clocks, so a clock rolled back or a paused timer cannot keep a check fresh', () => {
    const rec = { wall: T0, mono: 1_000 };
    assert.equal(elapsedSince(rec, T0 + 5 * MIN, 1_000 + 5 * MIN), 5 * MIN);
    assert.equal(elapsedSince(rec, T0 - 3_600_000 + 30 * MIN, 1_000 + 30 * MIN), 30 * MIN); // wall clock moved back an hour
    assert.equal(elapsedSince(rec, T0 + 30 * MIN, 1_000 + MIN), 30 * MIN); // monotonic clock paused through a suspend
    assert.equal(statusLine(body(), 0, elapsedSince(rec, T0 - 3_600_000 + 30 * MIN, 1_000 + 30 * MIN)).state, 'stale');
  });

  it('a wrong browser clock does not move the expiry: ages come from the server\'s evaluatedAt', () => {
    const skewed = T0 + 3 * 3_600_000; // the browser is 3 hours ahead
    assert.equal(statusLine(body(), skewed, skewed + 4 * MIN).state, 'up');
    assert.equal(statusLine(body(), skewed, skewed + 5 * MIN + 1).state, 'stale');
  });

  it('names failing and overdue checks; no body, no checks or a bad body is stale', () => {
    const b = body();
    b.checks[2].state = 'down';
    b.checks[3].state = 'stale';
    assert.deepEqual(statusLine(b, T0, T0), { state: 'degraded', text: '4 of 6 live checks passing. Failing: Mint lookup. Overdue: Program lookup. Last check 20 min ago.' });
    const all = body({ fails: 1, lastGoodAt: iso(30 * MIN) });
    assert.equal(statusLine(all, T0, T0).state, 'down');
    for (const bad of [null, {}, { evaluatedAt: 'x', checks: b.checks }, { evaluatedAt: b.evaluatedAt, checks: [] }]) {
      assert.equal(statusLine(bad, T0, T0).state, 'stale');
    }
  });
});

describe('static: styles, config and mirror hygiene', () => {
  const read = (p) => readFileSync(resolve(ROOT, p), 'utf8');

  it('status styles use existing tokens only and never animate', () => {
    const rules = read('public/styles.css').split('\n').filter((l) => l.includes('.status-'));
    assert.ok(rules.length >= 4);
    for (const r of rules) {
      assert.doesNotMatch(r, /#[0-9a-f]{3,8}\b|rgb|hsl|animation|@keyframes/i, r);
      for (const [, name] of r.matchAll(/var\((--[a-z0-9-]+)\)/g)) assert.match(read('public/tokens.css'), new RegExp(`${name}:`), name);
    }
  });

  it('wrangler.jsonc carries no status source: that is the operator\'s call', () => {
    assert.doesNotMatch(read('wrangler.jsonc'), /STATUS_SOURCE|"services"|workers\.dev/);
  });

  it('names no private monitor, host or check id', () => {
    // Built from parts so this file passes its own check.
    const banned = new RegExp(`${'vil'}${'la'}|lean-directory-(${KEYS.join('|')})|${'kaylum'}${'ai'}`, 'i');
    const files = ['src/status.mjs', 'src/worker.mjs', 'public/status-line.js', 'public/app.js', 'public/index.html', 'test/status.test.mjs',
      'wrangler.jsonc', '../../docs/CONTRACTS.md'];
    // The plan folder is private and absent from the public mirror.
    for (const p of ['../../docs/plan/wave-2/NOTES-B.md', '../../docs/plan/wave-2/status-browser-check.mjs']) if (existsSync(resolve(ROOT, p))) files.push(p);
    for (const p of files) {
      assert.doesNotMatch(read(p), banned, p);
    }
  });
});
