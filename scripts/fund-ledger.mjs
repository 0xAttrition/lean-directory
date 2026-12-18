#!/usr/bin/env node
// Rebuilds the $LDR fee ledger from mainnet alone, so anyone can check registry/fund.json.
//   node scripts/fund-ledger.mjs [--rpc <url>] [--out registry/fund.json]
// Read-only JSON-RPC (getSignaturesForAddress, getTransaction). No key, nothing signed.
import { createHash } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { unexplained } from "../registry/fund-rules.mjs";
import { isSelfTest } from "../packages/x402-payout/src/order.mjs";
import { decodeBase58, encodeBase58, isOnCurve } from "../packages/mint-proof/src/index.mjs";

export const FUND = {
  mint: "63SErNtBMa4oM2P2QFFu62YTzuNQCtxwBufH5rLHpump",
  feePda: "F7rSFefv75yrJhjH5bU27DTqVaKMNzCRwrgsw68cLnN9", // pump.fun social fee PDA, 10,000 bps, admin revoked
  wallet: "9tcoiUim24CRXkuNNziNU8S9pF9oANA2uV5Xs1Lu1vQu", // claims land here
};
/** Every payout sponsor the fund has used before the current X402_FEE_PAYER: add the old address here when rotating it,
 *  never remove one, so its transactions stay in the scan. */
export const PAST_SPONSORS = [];
const DUST = 1_000_000; // lamports; incoming transfers below 0.001 SOL are treated as address poisoning

const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
// pump.fun's bonding curve, fee and AMM programs: only their own log lines name a claim or a fee distribution.
const PUMP = new Set(["6EF8rrecthR5Dkzon8Nwu78hRvfCKubJ14M5uBEwF6P", "pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ", "pAMMBay6oceH9fJKBRHGP5D4bD4sWpmSwMn52FMfXEA"]);

/** "Instruction: X" names logged inside a pump.fun program's own invoke frame (a memo or any program can log that text). */
export function pumpInstructions(logs) {
  const stack = [];
  const out = [];
  for (const l of logs) {
    let m;
    if ((m = /^Program (\S+) invoke \[\d+\]$/.exec(l))) stack.push(m[1]);
    else if (/^Program \S+ (success|failed)/.test(l)) stack.pop();
    else if ((m = /^Program log: Instruction: (\w+)$/.exec(l)) && PUMP.has(stack.at(-1))) out.push(m[1]);
  }
  return out;
}

/** createAddressWithSeed(base, seed, owner): sha256(base || seed || owner), as the System Program derives it. */
export const seededAddress = (base, seed, owner = TOKEN_2022) =>
  encodeBase58(createHash("sha256").update(Buffer.concat([decodeBase58(base), Buffer.from(seed, "utf8"), decodeBase58(owner)])).digest());

/** The ids whose accounts the scan reads: every bounty that has been or may be opened, b-rehearsal, and each later
 *  self-test (b-rehearsal-2 to -99) once the public spends ledger names it (open records its fills there first). */
export const ledgerIds = (bounties, entries) => [...new Set([...bounties.filter((b) => b.status !== "upcoming").map((b) => b.id), "b-rehearsal",
  ...entries.map((e) => e.bounty).filter(isSelfTest)])];

/** Each bounty's reward account and payout burn account (packages/x402-payout/src/fund.mjs), keyed by address. The
 *  payout is signed by the payout key and the sponsor and never touches the wallet, so the scan reads these too. */
export function bountyAccounts(ids, vault = FUND.wallet) {
  const out = {};
  for (const bounty of ids) {
    out[seededAddress(vault, `lean-bounty:${bounty}`)] = { bounty, role: "reward" };
    out[seededAddress(vault, `lean-burn:${bounty}`)] = { bounty, role: "burn" };
  }
  return out;
}

// One row per transaction that touches the fund. Amounts in lamports, from the chain's own balance changes.
const STREAMFLOW = "strmRqUCoQUgGUan5YhzUZa6KqdzwX5L6FpUxfmKg5m";

/** find_program_address(seeds, program). */
export function findPda(seeds, program) {
  for (let bump = 255; bump >= 0; bump--) {
    const h = createHash("sha256").update(Buffer.concat([...seeds, Buffer.of(bump), decodeBase58(program), Buffer.from("ProgramDerivedAddress")])).digest();
    if (!isOnCurve(h)) return encodeBase58(h);
  }
  return null;
}

/** Streamflow's escrow for a contract: the PDA ["strm", contract] of the Streamflow program. */
export const streamflowEscrow = (contract) => findPda([Buffer.from("strm"), decodeBase58(contract)], STREAMFLOW);

/** The proof-gated bounty escrow on mainnet (programs/bounty-escrow); null until Kay deploys it (docs/bounties/ESCROW-MAINNET.md). */
export const ESCROW_PROGRAM = "VgcGtHzPR83hQ9Fq1BL3zDtq9M5SXoMEhhtBgnuTbRA"; // mainnet, deployed 13 Dec 2026 slot 480861109, sha256 253414d7...03c616

/** Each bounty's escrow, PDA ["escrow", fund authority, bounty id zero-padded to 32 bytes], keyed by address. A release
 *  touches neither the wallet nor a seeded bounty account, so the scan reads each escrow's own signatures. */
export function escrowAccounts(ids, program, authority = FUND.wallet) {
  const out = {};
  for (const bounty of ids) out[findPda([Buffer.from("escrow"), decodeBase58(authority), Buffer.from(bounty.padEnd(32, "\0"))], program)] = bounty;
  return out;
}

/** `sol_log_data` events (one base64 field per item) logged inside `program`'s own invoke frame, as arrays of Buffers. */
export function programEvents(logs, program) {
  const stack = [];
  const out = [];
  for (const l of logs) {
    let m;
    if ((m = /^Program (\S+) invoke \[\d+\]$/.exec(l))) stack.push(m[1]);
    else if (/^Program \S+ (success|failed)/.test(l)) stack.pop();
    else if ((m = /^Program data: (.*)$/.exec(l)) && stack.at(-1) === program) out.push(m[1].split(" ").map((x) => Buffer.from(x, "base64")));
  }
  return out;
}

export function classify(tx, f = FUND) {
  // A degraded RPC answer: never classify it (blockTime null would be written as 1970).
  if (!tx?.meta || tx.blockTime == null) throw new Error(`${tx?.transaction?.signatures?.[0] ?? "a transaction"} came back with no meta or block time; rerun, or use another --rpc`);
  const keys = [...tx.transaction.message.accountKeys.map((k) => (typeof k === "string" ? k : k.pubkey)), ...(tx.meta.loadedAddresses?.writable ?? []), ...(tx.meta.loadedAddresses?.readonly ?? [])]; // v0: lookup-table accounts follow the static keys
  const delta = (a) => {
    const i = keys.indexOf(a);
    return i < 0 ? 0 : tx.meta.postBalances[i] - tx.meta.preBalances[i];
  };
  const pump = pumpInstructions(tx.meta.logMessages || []);
  const row = { sig: tx.transaction.signatures[0], time: new Date(tx.blockTime * 1000).toISOString(), failed: !!tx.meta.err };
  const d = delta(f.wallet);
  const sponsors = f.sponsors ?? [];
  // A failed transaction still costs its fee and needs an entry when above 0: the wallet's, or a sponsor's (`payer`).
  if (row.failed) {
    const payer = d === 0 && sponsors.includes(keys[0]) ? keys[0] : null;
    return { ...row, kind: "failed", lamports: Math.max(0, -(payer ? delta(payer) : d)), ...(payer && { payer }) };
  }
  const accounts = f.accounts ?? {};
  const own = (x) => accounts[keys[x.accountIndex]];
  // The wallet's own $LDR (its bounty reward and burn accounts are counted on their own rows).
  const tok = (b) => (b || []).filter((x) => x.owner === f.wallet && x.mint === f.mint && !own(x)).reduce((n, x) => n + BigInt(x.uiTokenAmount.amount), 0n);
  const bought = tok(tx.meta.postTokenBalances) - tok(tx.meta.preTokenBalances);
  const tokOf = (b, a) => (b || []).filter((x) => keys[x.accountIndex] === a && x.mint === f.mint).reduce((n, x) => n + BigInt(x.uiTokenAmount.amount), 0n);
  const tokDelta = (a) => tokOf(tx.meta.postTokenBalances, a) - tokOf(tx.meta.preTokenBalances, a);
  // Escrowed bounties (programs/bounty-escrow): the vault's $LDR, by the token balances' owner (the escrow PDA). A row
  // comes from the escrow program's own event only when the vault's own balance change agrees with it.
  const escrows = f.escrows ?? {};
  const ownedDelta = (o) => { const s = (b) => (b || []).filter((x) => x.owner === o && x.mint === f.mint).reduce((n, x) => n + BigInt(x.uiTokenAmount.amount), 0n); return s(tx.meta.postTokenBalances) - s(tx.meta.preTokenBalances); };
  // One leg per escrow, so a second release in the same transaction is never hidden behind the first.
  const escLegs = [];
  const invoked = (tx.meta.logMessages || []).some((l) => l.startsWith(`Program ${f.escrowProgram} invoke`));
  for (const e of Object.keys(escrows).filter((a) => f.escrowProgram && keys.includes(a))) {
    const bounty = escrows[e], moved = ownedDelta(e);
    const ev = programEvents(tx.meta.logMessages || [], f.escrowProgram).filter((x) => x[1]?.length === 32 && encodeBase58(x[1]) === e);
    const rel = ev.find((x) => x[0].toString() === "ldr_release_v1" && x[8]?.length === 8);
    const back = ev.find((x) => ["ldr_withdraw_v1", "ldr_sweep_v1"].includes(x[0].toString()) && x[5]?.length === 8);
    const said = rel ? rel[8].readBigUInt64LE(0) : back ? back[5].readBigUInt64LE(0) : null;
    if (rel && moved === -said) escLegs.push({ kind: "payout", lamports: -delta(keys[0]), tokens: (-moved).toString(), bounty, payer: keys[0], escrow: e, payTo: encodeBase58(rel[3]), proofHash: rel[5].toString("hex") });
    else if (back && moved === -said) escLegs.push({ kind: "escrow_withdraw", lamports: -d, tokens: (-moved).toString(), bounty, escrow: e });
    // An open: the escrow program ran and the wallet's own $LDR fell by exactly what the escrow's accounts gained.
    else if (invoked && moved > 0n && bought === -moved) escLegs.push({ kind: "escrow_open", lamports: -d, tokens: moved.toString(), bounty, escrow: e });
    // $LDR leaving the escrow that no event accounts for exactly (or a truncated log) is money out, never hidden.
    else if (moved < 0n || said !== null) escLegs.push({ kind: "out", lamports: -d, tokens: (moved < 0n ? -moved : 0n).toString(), bounty, escrow: e, ...(said !== null && { event: said.toString(), mismatch: true }) });
  }
  if (escLegs.length) return { ...row, ...escLegs[0], ...(escLegs.length > 1 && { legs: escLegs.map(({ kind, bounty, tokens }) => ({ kind, bounty, tokens })) }) };
  // $LDR leaving any bounty account is never hidden by a claim or a fee distribution in the same transaction.
  const bountyDown = Object.keys(accounts).filter((a) => keys.includes(a)).reduce((n, a) => n + (tokDelta(a) < 0n ? -tokDelta(a) : 0n), 0n);
  // A bounty's reward or burn account, by its own balance changes (rent in lamports, $LDR in token balances). Every
  // bounty account the transaction touched is a leg. A burn is `burn` only when this transaction's own Token-2022 burn
  // instructions on that account destroyed exactly what it lost; otherwise the tokens moved (`out`).
  const ixs = [...(tx.transaction.message.instructions ?? []), ...(tx.meta.innerInstructions ?? []).flatMap((x) => x.instructions ?? [])];
  const burned = (a) => ixs.filter((ix) => ix.programId === TOKEN_2022 && /^burn(Checked)?$/.test(ix.parsed?.type ?? "") && ix.parsed.info?.account === a && ix.parsed.info.mint === f.mint)
    .reduce((n, ix) => n + BigInt(ix.parsed.info.amount ?? ix.parsed.info.tokenAmount?.amount ?? 0), 0n);
  const legs = [];
  for (const [a, { bounty, role }] of Object.entries(accounts)) {
    const i = keys.indexOf(a);
    if (i < 0) continue;
    const created = tx.meta.preBalances[i] === 0 && tx.meta.postBalances[i] > 0;
    const t = tokDelta(a);
    if (created && t === 0n) legs.push({ kind: role === "reward" ? "bounty_account" : "burn_account", lamports: -d, bounty });
    // The payout: the payout key moves the reward out as delegate; the sponsor (fee payer, keys[0]) pays the fee.
    else if (role === "reward" && t < 0n) legs.push({ kind: "payout", lamports: -delta(keys[0]), tokens: (-t).toString(), bounty, payer: keys[0] });
    // $LDR sent to a public bounty account by someone else (the fund wallet is not in the transaction): money in.
    else if (t > 0n && !keys.includes(f.wallet)) legs.push({ kind: "in-ldr", lamports: 0, tokens: t.toString(), bounty });
    // An account created and funded in one transaction (mainnet tx open and fund-burn) holds $LDR the vault already
    // had: an account opened, not a buy.
    else if (t > 0n) legs.push({ kind: created ? (role === "reward" ? "bounty_account" : "burn_account") : role === "reward" ? "reward_buy" : "buy", lamports: -d, tokens: t.toString(), bounty });
    // The payout key burning a reserve as its delegate (fund policy rule 5 as amended 12 Dec 2026): the sponsor pays the
    // fee, so the row carries the sponsor's spend (`payer`), which left the wallet once already as the sponsor's float.
    else if (role === "burn" && t < 0n && burned(a) === -t && keys[0] !== f.wallet) legs.push({ kind: "delegate_burn", lamports: -delta(keys[0]), tokens: (-t).toString(), bounty, payer: keys[0] });
    else if (role === "burn" && t < 0n) legs.push({ kind: burned(a) === -t ? "burn" : "out", lamports: -d, tokens: (-t).toString(), bounty });
  }
  // Open since 12 Dec 2026: the reward account and its burn reserve created and funded in one transaction from $LDR
  // the vault already had: the reserve leg is the burn set aside, not a separate buy or a bare account.
  for (const l of legs) if (l.kind === "burn_account" && l.tokens && legs.some((x) => x.kind === "bounty_account" && x.tokens && x.bounty === l.bounty)) l.kind = "burn_reserve";
  // Each leg's bounty needs its own entry (fund-rules.mjs); the transaction's SOL stays on the row, counted once.
  const legList = legs.map(({ kind, bounty, tokens }) => ({ kind, bounty, tokens }));
  if (pump.some((x) => x.startsWith("ClaimSocialFeePda"))) {
    // A claim moves SOL from the fee PDA to the wallet. Anything else gaining SOL in the same transaction, or $LDR
    // leaving the wallet, is money out that the wallet's net change would hide.
    const gainers = keys.filter((a) => a !== f.wallet && a !== f.feePda && delta(a) > 0);
    const outLamports = gainers.reduce((n, a) => n + delta(a), 0);
    const out = (bought < 0n ? -bought : 0n) + bountyDown;
    if (!gainers.length && !out) return { ...row, kind: "claim", lamports: d };
    return { ...row, kind: "claim_and_out", lamports: outLamports, claimed: -delta(f.feePda), net: d, to: gainers.sort((a, b) => delta(b) - delta(a))[0] ?? null, ...(out && { tokens: out.toString() }), ...(legs.length && { legs: legList }) };
  }
  // Fees distributed into the fee PDA, only when the wallet lost no more than its own fee for this transaction, none of
  // its $LDR and no bounty account lost $LDR: genuine logs never hide the wallet's own outflow. (The wallet often sends
  // the distribution itself; that fee stays on the row's transaction, as it always has.)
  const walletFee = keys[0] === f.wallet ? tx.meta.fee ?? 0 : 0;
  if (pump.some((x) => x.startsWith("DistributeCreatorFees")) && d >= -walletFee && bought >= 0n && !bountyDown) return { ...row, kind: "fees-in", lamports: delta(f.feePda) };
  // The row takes the first leg's kind.
  if (legs.length) return { ...row, ...legs[0], ...(legs.length > 1 && { legs: legList }) };
  // A sponsor's own transactions (the solver token accounts it creates): its SOL came from the wallet as an `out`
  // row, so these need entries but are not added to the totals again.
  if (sponsors.includes(keys[0]) && d === 0 && bought === 0n) return { ...row, kind: "sponsor", lamports: -delta(keys[0]) };
  // $LDR moved into a Streamflow contract is locked, not sold: SOL only pays its rent and fees. Only when all of it went
  // to an escrow created in this transaction, holding itself, at Streamflow's PDA for a contract also created here.
  if (bought < 0n && isStreamflowLock(tx, keys, f, -bought)) return { ...row, kind: "lock", lamports: -d, tokens: (-bought).toString() };
  // $LDR moved into a bounty escrow (Lean Directory's escrow program) is held for a solver, not sold: SOL pays rent.
  if (bought < 0n && isBountyEscrowOpen(tx, keys, f, -bought)) return { ...row, kind: "escrow", lamports: -d, tokens: (-bought).toString() };
  // $LDR arriving with no SOL out is a transfer in (not a buy, not money out).
  if (bought > 0n && d >= 0) return { ...row, kind: "in-ldr", lamports: d, tokens: bought.toString() };
  if (bought !== 0n) return { ...row, kind: bought > 0n ? "buy" : "sell", lamports: -d, tokens: bought.toString() }; // swaps of the coin itself, shown apart from spends
  if (d > 0 && d < DUST) return { ...row, kind: "dust", lamports: d, from: keys[0] };
  if (d < 0) {
    const to = keys.filter((a) => a !== f.wallet && delta(a) > 0).sort((a, b) => delta(b) - delta(a))[0] || null;
    return { ...row, kind: "out", lamports: -d, to };
  }
  return { ...row, kind: d > 0 ? "in-other" : "other", lamports: d };
}

const BOUNTY_ESCROW = "VgcGtHzPR83hQ9Fq1BL3zDtq9M5SXoMEhhtBgnuTbRA";
/** All of the $LDR went to a vault created here, held by an escrow account also created here, with the escrow program
 *  in the transaction. shortcut: does not re-derive the escrow PDA (the bounty seed is not in the tx); the row is a
 *  label only and still needs a written entry, so a wrong label cannot hide money. */
function isBountyEscrowOpen(tx, keys, f, amount) {
  if (!keys.includes(BOUNTY_ESCROW)) return false;
  const created = (i) => i >= 0 && tx.meta.preBalances[i] === 0 && tx.meta.postBalances[i] > 0;
  const pre = (i) => BigInt((tx.meta.preTokenBalances || []).find((x) => x.accountIndex === i && x.mint === f.mint)?.uiTokenAmount.amount ?? 0);
  return (tx.meta.postTokenBalances || []).some((x) => x.mint === f.mint && x.owner !== f.wallet && created(x.accountIndex) && created(keys.indexOf(x.owner))
    && BigInt(x.uiTokenAmount.amount) - pre(x.accountIndex) === amount);
}

function isStreamflowLock(tx, keys, f, amount) {
  if (!keys.includes(STREAMFLOW)) return false;
  const created = (i) => tx.meta.preBalances[i] === 0 && tx.meta.postBalances[i] > 0;
  const pre = (i) => BigInt((tx.meta.preTokenBalances || []).find((x) => x.accountIndex === i && x.mint === f.mint)?.uiTokenAmount.amount ?? 0);
  const escrowsHere = new Set(keys.filter((_, i) => created(i)).map(streamflowEscrow));
  return (tx.meta.postTokenBalances || []).some((x) => x.mint === f.mint && x.owner === keys[x.accountIndex] && created(x.accountIndex)
    && escrowsHere.has(keys[x.accountIndex]) && BigInt(x.uiTokenAmount.amount) - pre(x.accountIndex) === amount);
}

export function totals(rows) {
  const sum = (k) => rows.filter((r) => r.kind === k).reduce((s, r) => s + r.lamports, 0);
  // Bounty and burn account rent and the burn fee are wallet SOL spent; a reward buy straight from SOL is a buy.
  const claimedWithOut = rows.filter((r) => r.kind === "claim_and_out").reduce((n, r) => n + r.claimed, 0);
  // A failed transaction's fee is wallet SOL spent; a sponsor's (`payer`) is not, its SOL came from the wallet already.
  const walletFailed = rows.filter((r) => r.kind === "failed" && !r.payer).reduce((n, r) => n + r.lamports, 0);
  return { feesIn: sum("fees-in"), claimed: sum("claim") + claimedWithOut, spentOut: sum("out") + sum("escrow_open") + sum("escrow_withdraw") + sum("bounty_account") + sum("burn_account") + sum("burn") + sum("claim_and_out") + walletFailed, boughtLdr: sum("buy") + sum("reward_buy"), soldLdr: -sum("sell") || 0, otherIn: sum("in-other"), dustTxs: rows.filter((r) => r.kind === "dust").length };
}

export { unexplained };

/** The payout sponsors to scan: every past one and X402_FEE_PAYER in apps/workbench/wrangler.jsonc, once it is set. */
export const sponsorsFrom = (wrangler, past = PAST_SPONSORS) => [...new Set([...past, /"X402_FEE_PAYER":\s*"([1-9A-HJ-NP-Za-km-z]{32,44})"/.exec(wrangler)?.[1]].filter(Boolean))];

async function main() {
  const args = process.argv.slice(2);
  const opt = (n, d) => (args.includes(n) ? args[args.indexOf(n) + 1] : d);
  const rpcUrl = opt("--rpc", process.env.SOLANA_RPC_URL || "https://solana-rpc.publicnode.com");
  const out = opt("--out", "registry/fund.json");
  const rpc = async (method, params) => {
    for (let i = 0; i < 8; i++) {
      try {
        const j = await (await fetch(rpcUrl, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) })).json();
        if (j.result != null) return j.result;
      } catch {}
      await new Promise((r) => setTimeout(r, 2000 * (i + 1)));
    }
    throw new Error(`${method} returned nothing after 8 tries: ${JSON.stringify(params).slice(0, 120)}`);
  };
  const ids = ledgerIds(JSON.parse(readFileSync("registry/bounties.json", "utf8")).bounties, JSON.parse(readFileSync("registry/fund-spends.json", "utf8")).entries);
  // The payout sponsor (X402_FEE_PAYER in apps/workbench/wrangler.jsonc), once it is set.
  const sponsors = sponsorsFrom(readFileSync("apps/workbench/wrangler.jsonc", "utf8"));
  const escrows = ESCROW_PROGRAM ? escrowAccounts(ids, ESCROW_PROGRAM) : {};
  const f = { ...FUND, accounts: bountyAccounts(ids), sponsors, escrowProgram: ESCROW_PROGRAM, escrows };
  const sigs = new Map();
  for (const a of [FUND.feePda, FUND.wallet, ...Object.keys(f.accounts), ...Object.keys(escrows), ...sponsors]) {
    let before;
    for (;;) {
      const page = await rpc("getSignaturesForAddress", [a, { limit: 1000, before }]);
      page.forEach((s) => sigs.set(s.signature, s));
      if (page.length < 1000) break;
      before = page.at(-1).signature;
    }
  }
  const rows = [];
  for (const s of [...sigs.values()].sort((a, b) => a.blockTime - b.blockTime)) {
    rows.push(classify(await rpc("getTransaction", [s.signature, { encoding: "jsonParsed", maxSupportedTransactionVersion: 1 }]), f));
  }
  // Some public RPCs return a truncated or partial signature history: every saved row must be in the new scan, or nothing is written.
  try {
    const saved = JSON.parse(readFileSync(out, "utf8")).rows ?? [];
    const lost = saved.filter((r) => !sigs.has(r.sig));
    if (lost.length) throw new Error(`RPC history lacks ${lost.length} of the ${saved.length} transactions ${out} holds (first ${lost[0].sig}): history looks partial, not writing. Try --rpc <archive RPC>.`);
  } catch (e) { if (e.code !== "ENOENT") throw e; }
  const walletBalance = (await rpc("getBalance", [FUND.wallet])).value;
  const doc = { ...FUND, readAt: new Date().toISOString(), walletBalance, totals: totals(rows), rows };
  writeFileSync(out, JSON.stringify(doc, null, 2) + "\n");
  const sol = (l) => (l / 1e9).toFixed(4);
  const t = doc.totals;
  console.log(`${rows.length} txs | fees in ${sol(t.feesIn)} | claimed ${sol(t.claimed)} | out ${sol(t.spentOut)} | bought $LDR ${sol(t.boughtLdr)} | wallet ${sol(walletBalance)} | dust ${t.dustTxs} -> ${out}`);
  const missing = unexplained(rows, JSON.parse(readFileSync("registry/fund-spends.json", "utf8")).entries);
  for (const r of missing) console.error(`UNEXPLAINED ${r.kind} ${(r.lamports / 1e9).toFixed(4)} SOL ${r.sig}`);
  if (missing.length) process.exit(1);
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) main().catch((e) => { console.error(e.message); process.exit(1); });
