// Regenerates programdata-corpus.json from mainnet: for each program, the account that holds its
// ELF (ProgramData for the upgradeable loader, the program account for BPFLoader2), keeping the
// 45-byte header, the ELF header and both header tables, plus full bytes for the small programs.
// Program ids come from the pinned list below, then the Solana Explorer program and Serum lists (pinned
// commit), then OtterSec's public verified-programs list, until TARGET programs are kept.
// Programs on other loaders (native, loader v4) and closed programs are skipped.
// Usage: node packages/borsh-lean/scripts/fetch-corpus.mjs [target=128]
//   SOLANA_RPC_URL overrides the public RPC. Requests are paced at 2 per second, 429s retried.
import { writeFileSync } from 'node:fs';
import { encodeBase58 } from '../../mint-proof/src/index.mjs';

const RPC = process.env.SOLANA_RPC_URL || 'https://api.mainnet-beta.solana.com';
const TARGET = Number(process.argv[2] ?? 128);
const EXPLORER = 'https://raw.githubusercontent.com/solana-foundation/explorer/c36a08bf36b6d0b6295cc1c192a769c213aae793/';
const EXPLORER_LISTS = ['app/utils/programs.ts', 'packages/decoder-serum/src/program-ids.ts'];
const OTTERSEC_LIST = 'https://verify.osec.io/verified-programs';
const PINNED = [
  'Stake11111111111111111111111111111111111111', '5LjGrzfzd7KDpnWUU2nSzJCN5mmjETu7C7APxEoGvPdF',
  '7Lj8BRsQUJdHmGnGYWRLyi52Auu2QSJhr4xnHFt1JCDT', 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA',
  'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb', 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr',
  'JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4', 'whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc',
  'Config1111111111111111111111111111111111111', '12b3t1cNiAUoYLiWFEnFa4w6qYxVAiqCWU7KZuzLPYtH',
];
const FULL = new Set(['5LjGrzfzd7KDpnWUU2nSzJCN5mmjETu7C7APxEoGvPdF', '7Lj8BRsQUJdHmGnGYWRLyi52Auu2QSJhr4xnHFt1JCDT']);
const UPGRADEABLE = 'BPFLoaderUpgradeab1e11111111111111111111111';
const LOADER_V2 = 'BPFLoader2111111111111111111111111111111111';

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
let last = 0;
async function rpc(method, params) {
  for (let attempt = 0; ; attempt++) {
    await sleep(Math.max(0, last + 500 - Date.now()));
    last = Date.now();
    const res = await fetch(RPC, { method: 'POST', headers: { 'content-type': 'application/json' },
      body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) });
    if ((res.status === 429 || res.status >= 500) && attempt < 8) { await sleep(2000 * 2 ** Math.min(attempt, 4)); continue; }
    const body = await res.json();
    if (body.error) throw new Error(`${method}: ${JSON.stringify(body.error)}`);
    return body.result;
  }
}

async function account(address) {
  const r = await rpc('getAccountInfo', [address, { encoding: 'base64', commitment: 'confirmed' }]);
  const v = r?.value;
  return v ? { slot: r.context.slot, owner: v.owner, data: Buffer.from(v.data[0], 'base64') } : null;
}

async function candidates() {
  const ids = [...PINNED];
  // Every address in the Explorer lists; devnet-only and native ones fail the owner check below.
  for (const path of EXPLORER_LISTS) {
    const src = await (await fetch(EXPLORER + path)).text();
    ids.push(...(src.match(/\b[1-9A-HJ-NP-Za-km-z]{32,44}\b/g) ?? []));
  }
  for (let page = 1; ; page++) {
    const body = await (await fetch(`${OTTERSEC_LIST}/${page}`)).json();
    ids.push(...(body.verified_programs ?? []));
    if (!body.meta?.has_next_page) break;
    await sleep(500);
  }
  return [...new Set(ids)];
}

const out = { about: 'Real mainnet accounts for the borsh-lean differential test. Sparse: bytes not listed are zero. Regenerate with packages/borsh-lean/scripts/fetch-corpus.mjs.', programs: [] };
const ids = await candidates();
console.error(`${ids.length} candidate program ids`);
for (const id of ids) {
  if (out.programs.length >= TARGET) break;
  const prog = await account(id);
  if (!prog || ![UPGRADEABLE, LOADER_V2].includes(prog.owner)) continue;
  let holder = prog, address = id, elfAt = 0;
  if (prog.owner === UPGRADEABLE) {
    if (prog.data.length < 36 || prog.data.readUInt32LE(0) !== 2) continue;
    address = encodeBase58(prog.data.subarray(4, 36));
    holder = await account(address);
    if (!holder || holder.data.length <= 45) continue; // closed program
    elfAt = 45;
  }
  const d = holder.data;
  const ranges = [[0, Math.min(d.length, elfAt + 64)]];
  const elf = d.subarray(elfAt);
  if (!FULL.has(id) && elf.length >= 64) {
    const phoff = Number(elf.readBigUInt64LE(32)), shoff = Number(elf.readBigUInt64LE(40));
    ranges.push([elfAt + phoff, elfAt + phoff + elf.readUInt16LE(54) * elf.readUInt16LE(56)]);
    ranges.push([elfAt + shoff, elfAt + shoff + elf.readUInt16LE(58) * elf.readUInt16LE(60)]);
  }
  const chunks = (FULL.has(id) ? [[0, d.length]] : ranges)
    .map(([a, b]) => [Math.max(0, a), Math.min(d.length, b)]).filter(([a, b]) => b > a)
    .map(([a, b]) => ({ offset: a, base64: d.subarray(a, b).toString('base64') }));
  out.programs.push({ programId: id, account: address, owner: holder.owner, slot: holder.slot, length: d.length, elfOffset: elfAt, full: FULL.has(id), chunks });
  console.error(out.programs.length, id, holder.owner, d.length);
}
writeFileSync(new URL('../test/fixtures/programdata-corpus.json', import.meta.url), JSON.stringify(out, null, 1) + '\n');
