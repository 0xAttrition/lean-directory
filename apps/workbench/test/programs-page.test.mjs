import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import { encodeBase58 } from '../../../packages/mint-proof/src/index.mjs';
import { readProgram, renderProgramsPage, DEPLOYED } from '../src/programs-page.mjs';
import { verifyProgram } from '../../../registry/verify.mjs';
import { fakeChain, upgradeable, TOURNAMENT, TOURNAMENT_PD, TOURNAMENT_ELF } from './fake-chain.mjs';

// A real pinned program (deployed-programs.json) and its real ELF from the mainnet fixtures.
const P = DEPLOYED.programs.find((p) => p.id === TOURNAMENT);
const elf = Buffer.from(TOURNAMENT_ELF);

// A fake RPC: the program account points at the ProgramData account, which holds header + elf + tail.
function rpc({ authority = null, tail = Buffer.alloc(8), body = elf } = {}) {
  const auth = authority && encodeBase58(authority);
  return fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD, { authority: auth, slot: 100n, elf: body, tail }), slot: 555 }).fetchImpl;
}

describe('programs page chain read', () => {
  it('frozen and matching', async () => {
    const f = await readProgram(P, { fetchImpl: rpc() });
    assert.deepEqual(f, { live: true, slot: 555, upgradeAuthority: null, lastDeploySlot: 100, match: true });
  });
  it('reports the upgrade authority', async () => {
    const f = await readProgram(P, { fetchImpl: rpc({ authority: new Uint8Array(32).fill(9) }) });
    assert.equal(f.upgradeAuthority, encodeBase58(new Uint8Array(32).fill(9)));
  });
  it('different bytes do not match', async () => {
    const other = Buffer.from(elf); other[0] ^= 1;
    assert.equal((await readProgram(P, { fetchImpl: rpc({ body: other }) })).match, false);
  });
  it('extra non-zero bytes after the elf do not match', async () => {
    assert.equal((await readProgram(P, { fetchImpl: rpc({ tail: Buffer.from([0, 1]) }) })).match, false);
  });
  it('reads through the shared verifyProgram, so the page and lean-solana verify agree', async () => {
    const other = Buffer.from(elf); other[0] ^= 1;
    for (const fetchImpl of [rpc(), rpc({ body: other }), rpc({ authority: new Uint8Array(32).fill(9) })]) {
      const r = await verifyProgram({ programId: P.id, fetchImpl, rpcUrl: 'https://rpc.fake.test/' });
      assert.deepEqual(await readProgram(P, { fetchImpl }), { live: true, slot: r.slot, upgradeAuthority: r.upgrade.authority, lastDeploySlot: r.upgrade.lastDeploySlot, match: r.builds.registry.match });
    }
  });
  it('page falls back to the snapshot, uncached, when mainnet fails', async () => {
    const res = await renderProgramsPage({}, { fetchImpl: async () => { throw new Error('down'); }, cache: null });
    const html = await res.text();
    assert.equal(res.headers.get('cache-control'), 'no-store');
    assert.equal((html.match(/Mainnet could not be read just now/g) || []).length, DEPLOYED.programs.length);
    for (const p of DEPLOYED.programs) assert.ok(html.includes(p.sha256));
    assert.ok(!/official|endorsed|audited/i.test(html));
  });
});
