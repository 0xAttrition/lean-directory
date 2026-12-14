// SOL that anyone sends to a bounty's reward or burn address before tx open creates it. The address is derivable
// (vault + "lean-bounty:<id>" / "lean-burn:<id>"), so a plain transfer leaves a System Program account there. tx open
// takes that SOL back for the vault (TransferSolWithSeed) and creates the account in the same transaction, and
// preflight reads such an address as not created, so it never blocks another bounty's payout.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { mkdtempSync, readFileSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { generateKeyPairSigner, partiallySignTransaction } from '@solana/kit';
import { getTransferSolInstruction } from '@solana-program/system';
import { getTokenEncoder, TOKEN_2022_PROGRAM_ADDRESS } from '@solana-program/token-2022';
import { makeWorld, litesvmMissing, REWARD as R } from './world.mjs';
import { stepInstructions, unsignedTx, preflight, VAULT } from '../src/mainnet.mjs';
import { rewardAccountFor, burnAccountFor, ataFor, readTokenAccount, ensureRecipientAta, SYSTEM_PROGRAM } from '../src/fund.mjs';
import { decodeWire, sendIxs } from '../src/chain.mjs';
import { LDR_MINT } from '../src/facilitator.mjs';
import { MAINNET, signVerdict, sha256Hex, paymentRequiredFor, encodeHeader } from '../src/order.mjs';
import { cohortGitHub } from './cohort.mjs';

const REWARD = 1_500_000_000n;
const STRAY = 890_880n; // rent-exempt minimum of an account with no data
const fixture = JSON.parse(readFileSync(new URL('./fixtures/ldr-mint.json', import.meta.url), 'utf8'));
const none = { __option: 'None' };
const some = (value) => ({ __option: 'Some', value });
function fakeChain() {
  const accounts = new Map([[LDR_MINT, { owner: TOKEN_2022_PROGRAM_ADDRESS, data: Uint8Array.from(Buffer.from(fixture.data, 'base64')) }]]);
  const balances = new Map();
  const token = (addr, { owner = VAULT, amount = 0n, delegate = null, delegatedAmount = 0n } = {}) => accounts.set(addr, {
    owner: TOKEN_2022_PROGRAM_ADDRESS,
    data: getTokenEncoder().encode({ mint: LDR_MINT, owner, amount, delegate: delegate ? some(delegate) : none, state: 1, isNative: none, delegatedAmount, closeAuthority: none, extensions: none }),
  });
  const stray = (addr, lamports = STRAY) => { accounts.set(addr, { owner: SYSTEM_PROGRAM, data: new Uint8Array(0) }); balances.set(addr, lamports); };
  return {
    token, stray, accounts, balances,
    async getAccount(a) { return accounts.get(a) ?? null; },
    async getBalance(a) { return balances.get(a) ?? 0n; },
    async rentExempt() { return 2_074_080n; },
    async blockhash() { return { blockhash: '11111111111111111111111111111111', lastValidBlockHeight: 10n }; },
  };
}
const fillOf = (vault, mint, got) => async () => ({ found: true, err: null, logs: ['Program JUP6LkbZbjS1jKKwapdHNy74zcZ3tLUZoi5QNyVTaV4 invoke [1]'], fee: 5000n, balances: [{ address: vault, pre: 2_000_000_000n, post: 1_000_000_000n }], tokenBalances: [{ address: await ataFor(vault, mint), mint, pre: 0n, post: got }] });
const emptyLedger = () => { const p = join(mkdtempSync(join(tmpdir(), 'spends-')), 'fund-spends.json'); writeFileSync(p, JSON.stringify({ entries: [] })); return p; };

test('tx open: SOL sent to the reward and burn addresses goes back to the vault first, then both accounts are created as usual', async () => {
  const chain = fakeChain();
  const payout = (await generateKeyPairSigner()).address;
  chain.token(await ataFor(VAULT, LDR_MINT), { amount: 2n * REWARD });
  chain.txStatus = fillOf(VAULT, LDR_MINT, 2n * REWARD);
  const [ra, ba] = [await rewardAccountFor(VAULT, 'b-034'), await burnAccountFor(VAULT, 'b-034')];
  chain.stray(ra);
  chain.stray(ba, 5_000_000n);
  const { instructions } = await stepInstructions(chain, { step: 'open', bounty: 'b-034', payout, amount: REWARD, bought: ['fill'], spends: emptyLedger() });
  const sys = instructions.map((ix, i) => [i, ix]).filter(([, ix]) => ix.programAddress === SYSTEM_PROGRAM);
  // TransferSolWithSeed (11) then CreateAccountWithSeed (3), for the reward account, then again for the burn reserve.
  assert.deepEqual(sys.map(([, ix]) => ix.data[0]), [11, 3, 11, 3]);
  assert.deepEqual(sys.map(([i]) => i), [0, 1, 5, 6], 'each sweep comes right before its create');
  const sweeps = sys.filter(([, ix]) => ix.data[0] === 11).map(([, ix]) => ix);
  assert.deepEqual(sweeps.map((ix) => [ix.accounts[0].address, ix.accounts[2].address]), [[ra, VAULT], [ba, VAULT]], 'from the address, to the vault');
  assert.deepEqual(sweeps.map((ix) => new DataView(ix.data.buffer, ix.data.byteOffset).getBigUint64(4, true)), [STRAY, 5_000_000n], 'all of it');
});

test('tx open: nothing is swept when the addresses are untouched', async () => {
  const chain = fakeChain();
  const payout = (await generateKeyPairSigner()).address;
  chain.token(await ataFor(VAULT, LDR_MINT), { amount: 2n * REWARD });
  chain.txStatus = fillOf(VAULT, LDR_MINT, 2n * REWARD);
  const { instructions } = await stepInstructions(chain, { step: 'open', bounty: 'b-034', payout, amount: REWARD, bought: ['fill'], spends: emptyLedger() });
  assert.deepEqual(instructions.filter((ix) => ix.programAddress === SYSTEM_PROGRAM).map((ix) => ix.data[0]), [3, 3]);
});

test('tx open on LiteSVM: after a plain SOL transfer to both addresses, the open transaction lands and leaves the vault the SOL', { skip: litesvmMissing }, async () => {
  const w = await makeWorld({ bountyIds: [] });
  const other = await generateKeyPairSigner();
  w.svm.airdrop(other.address, 1_000_000_000n);
  const [ra, ba] = [await rewardAccountFor(w.vault.address, 'b-034'), await burnAccountFor(w.vault.address, 'b-034')];
  await sendIxs(w.chain, other, [getTransferSolInstruction({ source: other, destination: ra, amount: STRAY }), getTransferSolInstruction({ source: other, destination: ba, amount: STRAY })]);
  assert.equal((await w.chain.getAccount(ra)).owner, SYSTEM_PROGRAM);
  await w.buyer.buy({ amount: 2n * R, into: (await ensureRecipientAta(w.chain, w.vault, w.vault.address, w.mint)).ata });
  w.chain.txStatus = fillOf(w.vault.address, w.mint, 2n * R);
  const step = await stepInstructions(w.chain, { step: 'open', bounty: 'b-034', vault: w.vault.address, mint: w.mint, payout: w.payout.address, amount: R, bought: ['fill'], spends: emptyLedger() });
  const before = w.svm.getBalance(w.vault.address);
  const res = w.svm.sendTransaction(await partiallySignTransaction([w.vault.keyPair], decodeWire(unsignedTx(w.vault.address, step.instructions, await w.chain.blockhash()).base64)));
  assert.ok(!('err' in res) || !res.err?.(), `the open transaction failed: ${res.toString?.()}`);
  for (const a of [ra, ba]) {
    const acc = await readTokenAccount(w.chain, a);
    assert.equal(acc.owner, w.vault.address);
    assert.equal(acc.amount, R);
    assert.equal(acc.delegate, w.payout.address);
  }
  const rent = w.svm.getBalance(ra) + w.svm.getBalance(ba); // both accounts now hold exactly their rent
  assert.equal(before - w.svm.getBalance(w.vault.address), rent - 2n * STRAY + 5000n, 'the vault paid the rent and the fee, less the SOL it took back');
});

async function readyWorld() {
  const chain = fakeChain();
  const [payout, sponsor, solver] = await Promise.all([1, 2, 3].map(() => generateKeyPairSigner()));
  const k = await crypto.subtle.generateKey('Ed25519', true, ['sign', 'verify']);
  const checkerPubkey = Buffer.from(await crypto.subtle.exportKey('raw', k.publicKey)).toString('base64');
  const proof = new TextEncoder().encode('theorem stray : True := trivial\n');
  const v = await signVerdict({ bounty: 'b-001', proofSha256: await sha256Hex(proof), proofUrl: 'https://raw.test/Proof.lean', payTo: solver.address, mint: LDR_MINT, network: MAINNET, amount: String(REWARD), decimals: 6, commit: 'c'.repeat(40), checkedAt: '2026-12-12T00:00:00Z', pushedAt: '2026-12-12T00:00:00Z', accountCreatedAt: '2025-01-01T00:00:00Z', login: 'solver', pr: 7, userId: 4242 }, k.privateKey);
  const s = {
    vault: VAULT, mint: LDR_MINT, network: MAINNET, origin: 'https://lean.directory', sponsor: sponsor.address, payout: payout.address, checkerPubkey,
    verdictsUrl: 'https://v.test/v.json', facilitatorUrl: 'https://lean.directory/x402/facilitator', caps: { perBounty: String(REWARD), perMonth: String(3n * REWARD) },
    state: '/nonexistent/agent-state.json', bounties: [{ id: 'b-001', status: 'open', reward_ldr: '1500' }, { id: 'b-034', status: 'upcoming', reward_ldr: '1500' }], rehearsal: null,
  };
  chain.token(await rewardAccountFor(VAULT, 'b-001'), { amount: REWARD, delegate: payout.address, delegatedAmount: REWARD });
  chain.balances.set(sponsor.address, 50_000_000n);
  const fetchImpl = async (u) => {
    if (u === s.verdictsUrl) return Response.json({ verdicts: [v] });
    if (u === `${s.facilitatorUrl}/supported`) return Response.json({ kinds: [{ x402Version: 2, scheme: 'exact', network: MAINNET, extra: { feePayer: sponsor.address } }] });
    if (u === v.proofUrl) return new Response(proof);
    if (u.startsWith('https://lean.directory/x402/proofs/')) return new Response('{}', { status: 402, headers: { 'PAYMENT-REQUIRED': encodeHeader(paymentRequiredFor(v, sponsor.address, u)) } });
    return new Response('', { status: 404 });
  };
  return { chain, s, fetchImpl };
}

test('preflight: SOL sent to a not-yet-opened bounty\'s reward address does not block another bounty\'s payout', async () => {
  const w = await readyWorld();
  const failed = async () => (await preflight({ chain: w.chain, fetchImpl: w.fetchImpl, s: w.s, bounty: 'b-001', github: cohortGitHub })).checks.filter((c) => !c.ok).map((c) => `${c.name}: ${c.detail}`);
  assert.deepEqual(await failed(), [], 'b-001 is ready');
  w.chain.stray(await rewardAccountFor(VAULT, 'b-034'));
  assert.deepEqual(await failed(), [], 'still ready with SOL at b-034\'s reward address');
});
