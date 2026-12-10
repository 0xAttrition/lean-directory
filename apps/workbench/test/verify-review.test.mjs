// Regressions from the 9 Dec 2026 verify-program reviews (ops/strategy/2026-12-09-verify):
// Astra F3-F7 and Sol 1-4, as the reviewers wrote them.
import test from 'node:test';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import { handleApiRequest } from '../src/worker.mjs';
import { verifyProgram, formatReport, checkedFacts, hasMismatch } from '../../../registry/verify.mjs';
import { routeOf } from '../src/usage.mjs';
import { getAccount, getJson, contextFor, parseOtterSecStatus } from '../../../registry/programs-client.mjs';
import { createUpstreamBudget } from '../src/upstream-budget.mjs';
import { decodeBase58 } from '../../../packages/mint-proof/src/index.mjs';
import { fakeChain, upgradeable, TOURNAMENT, TOURNAMENT_PD, TOURNAMENT_ELF, KEY, LOADER_V4, NATIVE, RPC } from './fake-chain.mjs';

const STAKE = 'Stake11111111111111111111111111111111111111';

test('Astra F3 / Sol 3: unread deployed bytes leave the recorded proofs visibly unbound', async () => {
  const report = await verifyProgram({ programId: STAKE, rpcUrl: RPC, fetchImpl: fakeChain().fetchImpl });
  assert.equal(report.state, 'not-found');
  assert.ok(report.checked.some((c) => c.level === 'proved about deployed bytes' && c.stale === null));
  const text = formatReport(report);
  const section = text.split('Machine-checked\n')[1].split('\nNot checked')[0];
  assert.match(section, /unknown|not compared|not bound|not checked against|bytes were not read/i);
  assert.match(text.replace(/\s+/g, ' '), /unbound|binding (?:is )?unknown|deployed bytes (?:were )?not (?:read|compared)/i);
});

test('Astra F4: an RPC account result needs an explicit value', async () => {
  const ctx = contextFor({ rpcUrl: RPC, fetchImpl: async () => Response.json({ result: { context: { slot: 1 } } }) });
  await assert.rejects(getAccount(ctx, TOURNAMENT), /rpc/);
});

test('Sol 2: a malformed RPC value is a 503 and never enters the shared cache', async () => {
  const entries = new Map();
  const cache = {
    match: async (key) => entries.get(key.url)?.clone(),
    put: async (key, value) => { entries.set(key.url, value.clone()); },
  };
  const fetchImpl = async () => Response.json({ jsonrpc: '2.0', id: 1, result: { context: { slot: 900 } } });
  const res = await handleApiRequest(new Request(`https://lean.directory/v1/verify/${TOURNAMENT}`), { SOLANA_RPC_URL: RPC }, { fetchImpl, cache });
  assert.equal(res.status, 503);
  assert.equal(entries.size, 0);
});

test('Astra F5: the reported read slot is not older than the reported deployment', async () => {
  const chain = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD, { slot: 105n }), slot: 110 });
  let reads = 0;
  const fetchImpl = async (url, init) => {
    const response = await chain.fetchImpl(url, init);
    if (String(url) !== RPC) return response;
    const body = await response.json();
    body.result.context.slot = ++reads === 1 ? 100 : 110;
    return Response.json(body);
  };
  const report = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl });
  assert.ok(report.slot >= report.upgrade.lastDeploySlot, `read slot ${report.slot} precedes deployment ${report.upgrade.lastDeploySlot}`);
});

test('Sol 1: ProgramData reads older than the program-account read are rejected', async () => {
  const chain = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD), slot: 479000800 });
  const fetchImpl = async (url, init) => {
    if (String(url) !== RPC) return chain.fetchImpl(url, init);
    const req = JSON.parse(init.body);
    if (req.method === 'getAccountInfo' && req.params[1].minContextSlot >= 479000900) {
      return Response.json({ jsonrpc: '2.0', id: 1, error: { code: -32016, message: 'Minimum context slot has not been reached' } });
    }
    const res = await chain.fetchImpl(url, init);
    const body = await res.json();
    if (req.params[0] === TOURNAMENT) body.result.context.slot = 479000900;
    return Response.json(body);
  };
  await assert.rejects(verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl }), /context|slot|rpc error response/);
});

test('Astra F6: a cache hit keeps its age', async () => {
  const cached = Response.json({ schema: 1 }, { headers: { 'cache-control': 'max-age=600', age: '590' } });
  const response = await handleApiRequest(new Request(`https://lean.directory/v1/verify/${TOURNAMENT}`), {}, {
    cache: { match: async () => cached.clone() },
    fetchImpl: async () => { throw new Error('Cache hit must not fetch'); },
  });
  const maxAge = Number(/max-age=(\d+)/.exec(response.headers.get('cache-control'))?.[1]);
  const age = Number(response.headers.get('age') || 0);
  assert.ok(maxAge - age <= 10, `remaining freshness was reset to ${maxAge - age} seconds`);
});

test('Astra F6: a stored date counts as age when the cache gives none', async () => {
  const stored = new Date('2026-12-09T00:00:00Z');
  const cached = Response.json({ schema: 1 }, { headers: { 'cache-control': 'max-age=600', date: stored.toUTCString() } });
  const response = await handleApiRequest(new Request(`https://lean.directory/v1/verify/${TOURNAMENT}`), {}, {
    cache: { match: async () => cached.clone() },
    fetchImpl: async () => { throw new Error('Cache hit must not fetch'); },
    now: () => new Date(stored.getTime() + 595_000),
  });
  assert.equal(response.headers.get('age'), '595');
});

const v4Account = ({ slot = 777n, keyByte = null, status = 1n } = {}) => {
  const data = new Uint8Array(48 + TOURNAMENT_ELF.length);
  const view = new DataView(data.buffer);
  view.setBigUint64(0, slot, true);
  if (keyByte === null) data.set(decodeBase58(KEY), 8); else data.fill(keyByte, 8, 40);
  view.setBigUint64(40, status, true);
  data.set(TOURNAMENT_ELF, 48);
  return fakeChain({ accounts: { [TOURNAMENT]: { owner: LOADER_V4, executable: true, data } } });
};

test('Astra F7: retracted loader-v4 bytes are not a deployed program', async () => {
  const report = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: v4Account({ status: 0n }).fetchImpl });
  assert.equal(report.state, 'retracted');
  assert.equal(report.upgrade.authority, KEY, 'the authority stays reported');
  assert.equal(report.bytes.elfSha256, null);
  assert.equal(report.builds.registry.match, null, 'no deployed-build verdict for retracted bytes');
});

test('Sol 4: loader v4 rejects a header that changes during the full read', async () => {
  const before = v4Account({ keyByte: 6, slot: 777n }), after = v4Account({ keyByte: 7, slot: 778n });
  let reads = 0;
  const fetchImpl = async (url, init) => {
    if (String(url) === RPC && JSON.parse(init.body).method === 'getAccountInfo') return (++reads === 1 ? before : after).fetchImpl(url, init);
    return after.fetchImpl(url, init);
  };
  await assert.rejects(verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl }), /changed during read/);
});

// Round 2 (ops/strategy/2026-12-09-verify-r2): Sol 1, 4, 5, 6 and Astra 1-5, as the reviewers wrote them where they did.
test('Sol r2 1: withdrawal_control keeps its excluded instructions', async () => {
  const facts = await checkedFacts(STAKE, null);
  for (const theorem of ['withdrawal_control']) {
    const scoped = facts.filter((c) => c.theorem === theorem);
    assert.equal(scoped.length, 2, 'the model fact and the open obligation');
    for (const fact of scoped) {
      assert.match(fact.text, /except.*split.*merge|excluding.*split.*merge/i);
      assert.deepEqual(fact.instructions, ['16 of 18: all except split and merge']);
      assert.ok(fact.notes);
    }
  }
  const report = await verifyProgram({ programId: STAKE, rpcUrl: RPC, fetchImpl: fakeChain().fetchImpl });
  assert.match(formatReport(report).replace(/\s+/g, ' '), /Instructions: 16 of 18: all except split and merge\./);
});

test('Sol r2 4 / Astra r2 5: old-context Otter Verify records stay outside the bounded report', async () => {
  const str = (s) => { const b = Buffer.from(s); const n = Buffer.alloc(4); n.writeUInt32LE(b.length); return Buffer.concat([n, b]); };
  const disc = createHash('sha256').update('account:BuildParams').digest().subarray(0, 8);
  const tail = Buffer.alloc(8); tail.writeBigUInt64LE(1n);
  const data = Buffer.concat([disc, decodeBase58(TOURNAMENT), decodeBase58(KEY),
    str('0.6.0'), str('https://github.com/example/repository'), str('a'.repeat(40)), Buffer.alloc(4), tail]);
  const chain = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD, { authority: KEY }) });
  const record = (context, value) => async (url, init) => {
    if (String(url) === RPC && JSON.parse(init.body).method === 'getMultipleAccounts') return Response.json({ result: { context, value } });
    return chain.fetchImpl(url, init);
  };
  const acct = { owner: 'verifycLy8mB96wd9wqq3WDXQwM4oU6r42Th37Db9fC', data: [data.toString('base64'), 'base64'] };
  const report = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: record({ slot: 1 }, [acct, null, null]) });
  assert.ok(report.firstSlot > 1);
  assert.equal(report.builds.ottersec.buildRecord, null);
  assert.equal(report.builds.ottersec.buildRecordAvailable, false);
  // A short value array is an incomplete answer, not an absent record.
  const short = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: record({ slot: 479000000 }, [null]) });
  assert.equal(short.builds.ottersec.buildRecordAvailable, false);
  // A record read at a newer slot moves the reported range.
  const newer = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: record({ slot: 479000050 }, [acct, null, null]) });
  assert.equal(newer.builds.ottersec.buildRecord.signer, KEY);
  assert.equal(newer.slot, 479000050);
});

test('Sol r2 5: a non-executable native-loader-owned account is not a builtin program', async () => {
  const chain = fakeChain({ accounts: { [TOURNAMENT]: { owner: NATIVE, executable: false, data: new Uint8Array() } } });
  const report = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: chain.fetchImpl });
  assert.equal(report.state, 'not-executable');
});

test('Sol r2 6: a present OtterSec hash with unread live bytes is not an absent hash', async () => {
  const chain = fakeChain({
    accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD, { closed: true }),
    osec: { [TOURNAMENT]: { is_verified: true, executable_hash: 'a'.repeat(64) } },
  });
  const report = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: chain.fetchImpl });
  assert.equal(report.builds.ottersec.hashMatch, null);
  assert.ok(report.builds.ottersec.executableHash);
  const text = formatReport(report).replace(/\s+/g, ' ');
  assert.doesNotMatch(text, /OtterSec verified build: No verified build hash to compare/);
  assert.match(text, /Not compared: no deployed bytes were hashed/);
});

// A body that would be 32 MiB, served 1 MiB at a time; pulled counts the chunks read.
const bigBody = () => {
  const s = { pulled: 0 };
  s.stream = new ReadableStream({ pull(c) { if (++s.pulled > 32) c.close(); else c.enqueue(new Uint8Array(1024 * 1024).fill(32)); } });
  return s;
};

test('Astra r2 1: getJson stops reading at its byte ceiling', async () => {
  const body = bigBody();
  await assert.rejects(getJson(async () => new Response(body.stream), 'rpc', RPC, {}, 1000), /rpc response too large/);
  assert.ok(body.pulled <= 4, `read ${body.pulled} MiB`);
  const err = bigBody();
  await assert.rejects(getJson(async () => new Response(err.stream, { status: 500 }), 'ottersec', RPC, {}, 1000), /ottersec http 500/);
  assert.ok(err.pulled <= 1, 'a failed response body is not read');
});

test('Astra r2 1: the upstream budget does not buffer an oversized body', async () => {
  const body = bigBody();
  const budget = createUpstreamBudget({ fetchImpl: async () => new Response(body.stream) });
  await assert.rejects(budget(RPC), /Upstream request failed/);
  assert.ok(body.pulled <= 10, `buffered ${body.pulled} MiB`);
});

test('Astra r2 3: an account without the fields verify reads is malformed, not a verdict', async () => {
  const good = { owner: TOURNAMENT, executable: true, lamports: 1, space: 0, data: ['', 'base64'] };
  for (const value of [
    { ...good, executable: undefined }, { ...good, executable: 'yes' }, { ...good, owner: 'not a key' },
    { ...good, space: -1 }, { ...good, space: 1.5 }, { ...good, data: 'AAAA' }, { ...good, data: ['', 'base58'] },
  ]) {
    const ctx = contextFor({ rpcUrl: RPC, fetchImpl: async () => Response.json({ result: { context: { slot: 1 }, value } }) });
    await assert.rejects(getAccount(ctx, TOURNAMENT), /rpc malformed account/, JSON.stringify(value));
  }
  const ctx = contextFor({ rpcUrl: RPC, fetchImpl: async () => Response.json({ result: { context: { slot: -1 }, value: good } }) });
  await assert.rejects(getAccount(ctx, TOURNAMENT, null, { withSlot: true }), /rpc context slot/);
});

test('Astra r2 4: upstream hashes with terminal controls never reach the report or its text', async () => {
  const evil = `\x1b[2K\x1b[1A${'a'.repeat(64)}`;
  assert.equal(parseOtterSecStatus({ is_verified: true, executable_hash: evil, on_chain_hash: evil }).executableHash, null);
  assert.equal(parseOtterSecStatus({ is_verified: true, executable_hash: 'b'.repeat(63) }).executableHash, null);
  assert.equal(parseOtterSecStatus({ is_verified: true, executable_hash: 'B'.repeat(64) }).executableHash, 'b'.repeat(64));
  const chain = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD), osec: { [TOURNAMENT]: { is_verified: true, executable_hash: evil, on_chain_hash: evil } } });
  const report = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: chain.fetchImpl });
  assert.equal(report.builds.ottersec.executableHash, null);
  // Defence in depth: the formatter drops control characters from any text it prints.
  const text = formatReport({ ...report, upgrade: { ...report.upgrade, route: `Owned by \x1b]0;x\x07${TOURNAMENT}.` } }, { color: false });
  assert.doesNotMatch(text, /[\x00-\x09\x0b-\x1f\x7f-\x9f]/);
});

test('Astra r2 3: a deploy slot past 2^53 is malformed, not a rounded number', async () => {
  const chain = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD, { slot: 2n ** 60n }) });
  await assert.rejects(verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: chain.fetchImpl }), /rpc deploy slot out of range/);
});

// Follow-up: public RPC answers -32016 "Minimum context slot has not been reached" (code and message
// observed live on api.mainnet-beta.solana.com, 9 Dec 2026) when a load-balanced node lags the one before.
const notReached = { jsonrpc: '2.0', id: 1, error: { code: -32016, message: 'Minimum context slot has not been reached', data: { contextSlot: 1 } } };

test('Follow-up: a lagging node (-32016) gets one retry before the read fails', async () => {
  const good = { owner: TOURNAMENT, executable: true, lamports: 1, space: 0, data: ['', 'base64'] };
  let calls = 0;
  const once = contextFor({ rpcUrl: RPC, fetchImpl: async () => (++calls === 1 ? Response.json(notReached) : Response.json({ result: { context: { slot: 10 }, value: good } })) });
  once.minContextSlot = 10;
  assert.equal((await getAccount(once, TOURNAMENT)).owner, TOURNAMENT);
  assert.equal(calls, 2);
  calls = 0;
  const always = contextFor({ rpcUrl: RPC, fetchImpl: async () => { calls++; return Response.json(notReached); } });
  always.minContextSlot = 10;
  await assert.rejects(getAccount(always, TOURNAMENT), /rpc context slot not reached/);
  assert.equal(calls, 2);
});

test('Follow-up: a build-record read that keeps failing leaves the report, with the record unavailable', async () => {
  const chain = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD) });
  const fetchImpl = async (url, init) => (String(url) === RPC && JSON.parse(init.body).method === 'getMultipleAccounts'
    ? Response.json(notReached) : chain.fetchImpl(url, init));
  const report = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl });
  assert.equal(report.state, 'program');
  assert.equal(report.builds.ottersec.buildRecord, null);
  assert.equal(report.builds.ottersec.buildRecordAvailable, false);
  assert.ok(report.notChecked.includes('The Otter Verify build record could not be read.'));
});

// Round 3: the stress test (ops/strategy/2026-12-09-verify-r2/STRESS.md).
test('Stress F1: malformed percent-encoding in any /v1 path is a JSON 400, not a thrown Worker', async () => {
  const { default: worker } = await import('../src/worker.mjs');
  assert.doesNotThrow(() => routeOf('/v1/verify/%E0%A4%A'));
  for (const route of ['verify', 'tools', 'programs', 'mint']) {
    const res = await worker.fetch(new Request(`https://lean.directory/v1/${route}/%E0%A4%A`), {});
    assert.equal(res.status, 400, route);
    assert.equal((await res.json()).ok, false);
  }
});

test('Stress F2: an upstream-failure 503 says when to retry and is never cached', async () => {
  let puts = 0;
  const cache = { match: async () => undefined, put: async () => { puts++; } };
  const fetchImpl = async () => { throw new Error('down'); };
  const verify = await handleApiRequest(new Request(`https://lean.directory/v1/verify/${TOURNAMENT}`), { SOLANA_RPC_URL: RPC }, { fetchImpl, cache });
  assert.equal(verify.status, 503);
  assert.equal(verify.headers.get('retry-after'), '5');
  assert.equal(verify.headers.get('cache-control'), 'no-store');
  const program = await handleApiRequest(new Request(`https://lean.directory/v1/programs/${TOURNAMENT}`), { SOLANA_RPC_URL: RPC }, { fetchImpl, cache });
  assert.equal(program.status, 503);
  assert.equal(program.headers.get('retry-after'), '5');
  assert.equal(program.headers.get('cache-control'), 'no-store');
  assert.equal(puts, 0);
});

test('Stress F3: /v1/verify/:id?format=text is the CLI text as text/plain, cached or not', async () => {
  const entries = new Map();
  const cache = { match: async (k) => entries.get(k.url)?.clone(), put: async (k, v) => { entries.set(k.url, v.clone()); } };
  const { fetchImpl } = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD) });
  for (let i = 0; i < 2; i++) {
    const res = await handleApiRequest(new Request(`https://lean.directory/v1/verify/${TOURNAMENT}?format=text`), { SOLANA_RPC_URL: RPC }, { fetchImpl, cache });
    assert.equal(res.status, 200);
    assert.match(res.headers.get('content-type'), /^text\/plain/);
    const text = await res.text();
    assert.ok(text.startsWith(`${TOURNAMENT} on mainnet-beta\n`), text.slice(0, 80));
    assert.match(text, /\nNot checked\n/);
  }
  assert.equal(entries.size, 1, 'the second request was a cache hit');
});

test('Stress F4: the API path, through the upstream budget, retries a lagging node once', async () => {
  const chain = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD) });
  let lagged = 0;
  const upstream = async (url, init) => {
    if (String(url) === RPC && JSON.parse(init.body).params[1]?.minContextSlot != null && lagged++ === 0) return Response.json(notReached);
    return chain.fetchImpl(url, init);
  };
  const res = await handleApiRequest(new Request(`https://lean.directory/v1/verify/${TOURNAMENT}`), { SOLANA_RPC_URL: RPC }, { fetchImpl: createUpstreamBudget({ fetchImpl: upstream }), cache: null });
  assert.equal(res.status, 200);
  assert.equal((await res.json()).state, 'program');
});

test('Stress F7: an account that is not a program never costs an OtterSec call', async () => {
  const chain = fakeChain({ accounts: { [TOURNAMENT]: { owner: KEY, executable: false, data: new Uint8Array(8) } } });
  const report = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: chain.fetchImpl });
  assert.equal(report.state, 'not-executable');
  assert.equal(report.builds.ottersec, null);
  assert.ok(!chain.calls.some((u) => u.includes('/status/')));
});

test('Stress F8: an OtterSec record for an earlier deploy is not compared; one for this deploy still is', async () => {
  const base = await verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD) }).fetchImpl });
  const live = base.bytes.solanaVerifyHash;
  const run = (osec) => verifyProgram({ programId: TOURNAMENT, rpcUrl: RPC, fetchImpl: fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD), osec: { [TOURNAMENT]: osec } }).fetchImpl });
  const earlier = await run({ is_verified: false, on_chain_hash: 'c'.repeat(64), executable_hash: 'd'.repeat(64) });
  assert.equal(earlier.builds.ottersec.hashMatch, null);
  assert.equal(hasMismatch(earlier), false, 'no exit 2');
  assert.match(formatReport(earlier).replace(/\s+/g, ' '), /OtterSec's record is for an earlier deploy; not compared/);
  const current = await run({ is_verified: true, on_chain_hash: live, executable_hash: 'd'.repeat(64) });
  assert.equal(current.builds.ottersec.hashMatch, false);
  assert.equal(hasMismatch(current), true, 'exit 2');
});
