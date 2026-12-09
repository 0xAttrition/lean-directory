// A fake Solana RPC plus OtterSec /status for verifyProgram tests, built from the real mainnet
// fixtures in packages/borsh-lean/test/fixtures/programdata-corpus.json.
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { decodeBase58 } from '../../../packages/mint-proof/src/index.mjs';

const ROOT = resolve(import.meta.dirname, '../../..');
export const CORPUS = JSON.parse(readFileSync(resolve(ROOT, 'packages/borsh-lean/test/fixtures/programdata-corpus.json'), 'utf8'));
export const RPC = 'https://rpc.fake.test/';

export const UPGRADEABLE = 'BPFLoaderUpgradeab1e11111111111111111111111';
export const LOADER_V2 = 'BPFLoader2111111111111111111111111111111111';
export const LOADER_V4 = 'LoaderV411111111111111111111111111111111111';
export const NATIVE = 'NativeLoader1111111111111111111111111111111';
// Real ids from the test list. TOURNAMENT has a registry pin (deployed-programs.json) and full fixture bytes.
export const TOURNAMENT = '5LjGrzfzd7KDpnWUU2nSzJCN5mmjETu7C7APxEoGvPdF';
export const TOURNAMENT_PD = 'HVdSaCER8hoyomPvWBokyYfgzrw2uBBS4kLUGeRUBH4C';
export const KEY = '9VWiUUhgNoRwTH5NVehYJEDwcotwYX3VgW4MChiHPAqU';

/** Fixture account bytes: listed chunks at their offsets, zero elsewhere. */
export function corpusBytes(p) {
  const out = new Uint8Array(p.length);
  for (const c of p.chunks) out.set(Buffer.from(c.base64, 'base64'), c.offset);
  return out;
}

/** The real 7,224-byte tournament ELF (its sha256 is pinned in registry/deployed-programs.json). */
export const TOURNAMENT_ELF = (() => {
  const p = CORPUS.programs.find((x) => x.programId === TOURNAMENT);
  return corpusBytes(p).subarray(45, 45 + 7224);
})();

/** ProgramData bytes: header (tag, slot, authority option) + ELF + tail. */
export function programData({ authority = null, slot = 478662703n, elf = TOURNAMENT_ELF, tail = new Uint8Array(45), tag = 3, option } = {}) {
  const b = new Uint8Array(45 + elf.length + tail.length);
  const v = new DataView(b.buffer);
  v.setUint32(0, tag, true);
  v.setBigUint64(4, BigInt(slot), true);
  b[12] = option ?? (authority ? 1 : 0);
  if (authority) b.set(decodeBase58(authority), 13);
  b.set(elf, 45);
  b.set(tail, 45 + elf.length);
  return b;
}

/** Program account for the upgradeable loader pointing at pdAddress. */
export function programAccount(pdAddress) {
  const b = new Uint8Array(36);
  new DataView(b.buffer).setUint32(0, 2, true);
  b.set(decodeBase58(pdAddress), 4);
  return { owner: UPGRADEABLE, executable: true, data: b };
}

/** Accounts for an upgradeable program at id with ProgramData at pd. */
export const upgradeable = (id, pd, opts = {}) => ({
  [id]: programAccount(pd),
  ...(opts.closed ? {} : { [pd]: { owner: UPGRADEABLE, executable: false, data: opts.data ?? programData(opts), space: opts.space } }),
});

/**
 * fetchImpl for verifyProgram. accounts: { address: { owner, executable, data, space? } }.
 * osec: { programId: status body } | 'down'. fail: 'timeout' | an HTTP status for every RPC call.
 */
export function fakeChain({ accounts = {}, osec = {}, fail = null, slot = 479000000 } = {}) {
  const calls = [];
  const fetchImpl = async (url, init = {}) => {
    calls.push(String(url));
    const status = String(url).match(/\/status\/([^/?]+)$/);
    if (status) {
      if (osec === 'down') return new Response('unavailable', { status: 503 });
      return Response.json(osec[status[1]] ?? { is_verified: false, message: 'On chain program not verified', on_chain_hash: '', executable_hash: '', repo_url: '', commit: '', last_verified_at: null, is_frozen: false, is_closed: false });
    }
    if (fail === 'timeout') throw new DOMException('timed out', 'TimeoutError');
    if (fail) return new Response('', { status: fail });
    const { method, params } = JSON.parse(init.body);
    if (method === 'getMultipleAccounts') return Response.json({ jsonrpc: '2.0', id: 1, result: { context: { slot }, value: params[0].map(() => null) } });
    const [address, opts] = params;
    const a = accounts[address];
    if (!a) return Response.json({ jsonrpc: '2.0', id: 1, result: { context: { slot }, value: null } });
    const s = opts.dataSlice ? a.data.subarray(opts.dataSlice.offset, opts.dataSlice.offset + opts.dataSlice.length) : a.data;
    return Response.json({ jsonrpc: '2.0', id: 1, result: { context: { slot }, value: {
      owner: a.owner, executable: a.executable, lamports: 1, space: a.space ?? a.data.length, data: [Buffer.from(s).toString('base64'), 'base64'],
    } } });
  };
  return { fetchImpl, calls };
}
