// Regenerates programdata-corpus.json from mainnet: for each program, the account that holds its
// ELF (ProgramData for the upgradeable loader, the program account for BPFLoader2), keeping the
// 45-byte header, the ELF header and both header tables, plus full bytes for the small programs.
// Usage: node packages/borsh-lean/scripts/fetch-corpus.mjs   (SOLANA_RPC_URL overrides the public RPC)
import { writeFileSync } from 'node:fs';
import { encodeBase58 } from '../../mint-proof/src/index.mjs';

const RPC = process.env.SOLANA_RPC_URL || 'https://api.mainnet-beta.solana.com';
const PROGRAMS = [
  'Stake11111111111111111111111111111111111111', '5LjGrzfzd7KDpnWUU2nSzJCN5mmjETu7C7APxEoGvPdF',
  '7Lj8BRsQUJdHmGnGYWRLyi52Auu2QSJhr4xnHFt1JCDT', 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA',
  'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb', 'MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr',
  'JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4', 'whirLbMiicVdio4qvUfM5KAg6Ct8VwpYzGff3uctyCc',
  'Config1111111111111111111111111111111111111', '12b3t1cNiAUoYLiWFEnFa4w6qYxVAiqCWU7KZuzLPYtH',
];
const FULL = new Set(['5LjGrzfzd7KDpnWUU2nSzJCN5mmjETu7C7APxEoGvPdF', '7Lj8BRsQUJdHmGnGYWRLyi52Auu2QSJhr4xnHFt1JCDT']);
const UPGRADEABLE = 'BPFLoaderUpgradeab1e11111111111111111111111';

async function account(address) {
  const res = await fetch(RPC, { method: 'POST', headers: { 'content-type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getAccountInfo', params: [address, { encoding: 'base64', commitment: 'confirmed' }] }) });
  const body = await res.json();
  const v = body.result?.value;
  if (!v) throw new Error(`no account ${address}`);
  return { slot: body.result.context.slot, owner: v.owner, data: Buffer.from(v.data[0], 'base64') };
}

const out = { about: 'Real mainnet accounts for the borsh-lean differential test. Sparse: bytes not listed are zero. Regenerate with packages/borsh-lean/scripts/fetch-corpus.mjs.', programs: [] };
for (const id of PROGRAMS) {
  const prog = await account(id);
  let holder = prog, address = id, elfAt = 0;
  if (prog.owner === UPGRADEABLE) {
    address = encodeBase58(prog.data.subarray(4, 36));
    holder = await account(address);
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
  console.error(id, holder.owner, d.length);
}
writeFileSync(new URL('../test/fixtures/programdata-corpus.json', import.meta.url), JSON.stringify(out, null, 1) + '\n');
