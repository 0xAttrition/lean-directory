// Regressions from the 9 Dec 2026 verify-program reviews (ops/strategy/2026-12-09-verify):
// Astra F3-F7 and Sol 1-4, as the reviewers wrote them.
import test from 'node:test';
import assert from 'node:assert/strict';
import { handleApiRequest } from '../src/worker.mjs';
import { verifyProgram, formatReport } from '../../../registry/verify.mjs';
import { getAccount, contextFor } from '../../../registry/programs-client.mjs';
import { decodeBase58 } from '../../../packages/mint-proof/src/index.mjs';
import { fakeChain, upgradeable, TOURNAMENT, TOURNAMENT_PD, TOURNAMENT_ELF, KEY, LOADER_V4, RPC } from './fake-chain.mjs';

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
