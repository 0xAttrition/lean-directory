/**
 * Pre-sign transaction firewall. `firewallViolations` mirrors `AgentGuard.Firewall.violations`
 * rule for rule and in the same order; test/firewall.test.mjs runs shared vectors through both.
 * It checks top-level instructions only: inner (CPI) instructions are never seen.
 */
import {
  decodeTxString,
  decodeSolanaTransaction,
  classifyInstruction,
  TxDecodeError,
  DEBIT_KINDS,
  AUTHORITY_KINDS,
  AUTHORITY_INIT_KINDS,
  UPGRADE_KINDS,
  CLOSE_KINDS,
  NATIVE_MINTS,
} from "./tx-decoder.mjs";
import { validateFirewallInput } from "./firewall-validate.mjs";

export const RENT_EXEMPT_MIN_LAMPORTS = 890880n;

const T = "AgentGuard.Firewall.";
const RULES = {
  nonceWithAdmin: { theorem: `${T}durable_nonce_with_admin_blocked`, detail: "AdvanceNonceAccount plus an authority change, authority initialisation or program upgrade: a durable-nonce transaction does not expire, so this could be landed long after signing." },
  unknownDiscriminant: { theorem: `${T}unknown_discriminant_blocked`, detail: "An instruction for a recognised program has a discriminant, payload length or account count this decoder does not accept (fail closed)." },
  unresolvedAlt: { theorem: `${T}violations`, detail: "A v0 address lookup table was not supplied, so some accounts are unknown. Pass addressLookupTables." },
  unresolvedDebitSource: { theorem: `${T}violations`, detail: "A lamport-debiting instruction names an account behind an unresolved lookup table." },
  unquantifiedDebit: { theorem: `${T}allowed_debit_within_cap`, detail: "A debit from a tracked account depends on on-chain state (a close, sweep, merge or payer rent). Pass debitBounds with an upper bound for that instruction index." },
  programNotAllowed: { theorem: `${T}unlisted_program_blocked`, detail: "A top-level instruction calls a program outside policy.allowedPrograms." },
  authorityChange: { theorem: `${T}authority_operations_blocked`, detail: "An instruction replaces or removes an owner, delegate, lockup custodian, nonce, stake, mint or program authority (or changes a Token-2022 extension)." },
  authorityInit: { theorem: `${T}authority_operations_blocked`, detail: "An instruction establishes an authority on a new account, mint, buffer, program, nonce or stake account." },
  programUpgrade: { theorem: `${T}violations`, detail: "An instruction upgrades a program." },
  closeAccount: { theorem: `${T}violations`, detail: "An instruction closes an account, merges a stake account or sweeps lamports." },
  tokenApproval: { theorem: `${T}violations`, detail: "An instruction approves a token delegate." },
  tokenBurn: { theorem: `${T}violations`, detail: "An instruction burns tokens." },
  outflowCap: { theorem: `${T}allowed_outflow_within_cap`, detail: "Lamports debited from tracked accounts exceed policy.maxTotalOutflowLamports." },
  rentFloor: { theorem: `${T}allowed_outflow_within_cap`, detail: "The signer would fall below the rent floor (max(minRentFloorLamports, 890880)), or pays lamports with no signerBalanceLamports supplied." },
  // JS-only checks: tested, not proved; AgentGuard.Firewall does not model them.
  tokenOutflow: { theorem: null, detail: "JS-only check, not proved: a token Transfer, TransferChecked, Approve or Burn from a protected account moves a mint with no policy.tokenOutflowCaps entry, more than that mint's cap (summed per mint, token base units), or names no mint (plain Transfer and Approve); or a SetAuthority hands over a protected token account's owner or close authority." },
  feeCap: { theorem: null, detail: "JS-only check, not proved: the fee payer is protected and the fee (5000 lamports per signature plus compute unit price x unit limit, 1,400,000 units when no limit is set) exceeds policy.maxFeeLamports, or the fee plus the signer's outflow would take the signer below the rent floor." },
  signerAccountReshape: { theorem: null, detail: "JS-only check, not proved: System Allocate, AllocateWithSeed, Assign or AssignWithSeed targets a protected account, which would leave a wallet unable to pay fees or hold SOL." },
};

// tag -> [index of the first authority account, index of the mint or null]. Multisig signers follow the authority.
const TOKEN_OUT = { 3: [2, null], 4: [2, null], 6: [1, null], 8: [2, 1], 12: [3, 1], 13: [3, 1], 15: [2, 1], 26: [3, 1] };
const TOKEN_OUT_KINDS = new Set(["tokenTransfer", "tokenApprove", "tokenBurn", "tokenSetAuthority"]);
const RESHAPE_KINDS = new Set(["allocate", "allocateWithSeed", "assign", "assignWithSeed"]);
const MAX_COMPUTE_UNITS = 1_400_000n;
const LAMPORTS_PER_SIGNATURE = 5000n;

/** JS-only rules (see RULES): token units per mint, the fee, and reshaping a protected account. */
function extraViolations(policy, { instructions, protectedSet, signer, feePayer, signatureCount, signerBalance, signerOutflow }) {
  const isProtected = (a) => a == null || protectedSet.has(a); // an unresolved account may be ours
  const out = [];

  const tokenOutflows = [];
  const perMint = new Map();
  let unbounded = false;
  for (const ix of instructions) {
    const spec = TOKEN_OUT_KINDS.has(ix.kind) ? TOKEN_OUT[ix.data[0]] : undefined;
    if (!spec || ![ix.accounts[0], ...ix.accounts.slice(spec[0])].some(isProtected)) continue;
    // SetAuthority matters here only for AccountOwner (2) and CloseAccount (3) on a token account.
    if (ix.kind === "tokenSetAuthority" && ix.detail.authorityType !== 2 && ix.detail.authorityType !== 3) continue;
    const mint = spec[1] === null ? null : ix.accounts[spec[1]];
    if (ix.kind === "tokenTransfer" && NATIVE_MINTS.has(mint)) continue; // lamports, under the lamport cap
    const amount = ix.detail.amount === undefined ? null : BigInt(ix.detail.amount);
    tokenOutflows.push({ index: ix.index, kind: ix.kind, mint, amount: amount === null ? null : amount.toString() });
    if (mint == null || amount === null) unbounded = true;
    else perMint.set(mint, (perMint.get(mint) ?? 0n) + amount);
  }
  if (unbounded || [...perMint].some(([mint, sum]) => !policy.tokenCaps.has(mint) || sum > policy.tokenCaps.get(mint))) out.push("tokenOutflow");

  // Highest price and limit seen (duplicates fail on-chain anyway); no limit means the 1.4M maximum.
  const max = (a, b) => (a > b ? a : b);
  let price = 0n;
  let limit = null;
  for (const ix of instructions) {
    if (ix.detail.microLamportsPerUnit !== undefined) price = max(price, BigInt(ix.detail.microLamportsPerUnit));
    if (ix.detail.unitLimit !== undefined) limit = max(limit ?? 0n, BigInt(ix.detail.unitLimit));
  }
  const units = limit === null || limit > MAX_COMPUTE_UNITS ? MAX_COMPUTE_UNITS : limit;
  const fee = LAMPORTS_PER_SIGNATURE * BigInt(signatureCount) + (price * units + 999_999n) / 1_000_000n;
  if (protectedSet.has(feePayer)) {
    const floor = policy.minRentFloor > RENT_EXEMPT_MIN_LAMPORTS ? policy.minRentFloor : RENT_EXEMPT_MIN_LAMPORTS;
    const belowFloor = feePayer === signer && signerBalance !== null && signerOutflow + fee + floor > signerBalance;
    if (fee > policy.maxFee || belowFloor) out.push("feeCap");
  }

  if (instructions.some((ix) => RESHAPE_KINDS.has(ix.kind) && isProtected(ix.accounts[0]))) out.push("signerAccountReshape");
  return { rules: out, tokenOutflows, fee };
}

/**
 * Pure policy over classified instructions; mirrors `AgentGuard.Firewall.violations`.
 * policy: { maxOutflow, minRentFloor, allowedPrograms, enforceAllowlist, block* } (BigInt amounts)
 * ctx: { signer, owned, signerBalance (BigInt|null), altResolved,
 *        instructions: [{ programId, kind, source, controllers, unresolved, lamports (BigInt|null) }] }
 */
export function firewallViolations(policy, ctx) {
  const ixs = ctx.instructions;
  const any = (f) => ixs.some(f);
  const tracked = [ctx.signer, ...ctx.owned];
  const counts = (ix) =>
    DEBIT_KINDS.has(ix.kind) && ((ix.source !== null && tracked.includes(ix.source)) || ix.controllers.some((c) => tracked.includes(c)));
  const ownedOutflow = ixs.reduce((sum, ix) => (counts(ix) ? sum + (ix.lamports ?? 0n) : sum), 0n);
  const signerOutflow = ixs.reduce((sum, ix) => (DEBIT_KINDS.has(ix.kind) && ix.source === ctx.signer ? sum + (ix.lamports ?? 0n) : sum), 0n);
  const floor = policy.minRentFloor > RENT_EXEMPT_MIN_LAMPORTS ? policy.minRentFloor : RENT_EXEMPT_MIN_LAMPORTS;
  const rentOk = ctx.signerBalance === null ? signerOutflow === 0n : signerOutflow + floor <= ctx.signerBalance;
  const admin = (k) => AUTHORITY_KINDS.has(k) || AUTHORITY_INIT_KINDS.has(k) || UPGRADE_KINDS.has(k);

  const out = [];
  if (any((ix) => ix.kind === "advanceNonce") && any((ix) => admin(ix.kind))) out.push("nonceWithAdmin");
  if (any((ix) => ix.kind === "unknownDiscriminant")) out.push("unknownDiscriminant");
  if (policy.blockUnresolvedAlt && !ctx.altResolved) out.push("unresolvedAlt");
  if (any((ix) => DEBIT_KINDS.has(ix.kind) && (ix.source === null || ix.unresolved))) out.push("unresolvedDebitSource");
  if (any((ix) => counts(ix) && ix.lamports === null)) out.push("unquantifiedDebit");
  if (policy.enforceAllowlist && any((ix) => !policy.allowedPrograms.includes(ix.programId))) out.push("programNotAllowed");
  if (policy.blockAuthorityChanges && any((ix) => AUTHORITY_KINDS.has(ix.kind))) out.push("authorityChange");
  if (policy.blockAuthorityInit && any((ix) => AUTHORITY_INIT_KINDS.has(ix.kind))) out.push("authorityInit");
  if (policy.blockProgramUpgrades && any((ix) => UPGRADE_KINDS.has(ix.kind))) out.push("programUpgrade");
  if (policy.blockCloseAccount && any((ix) => CLOSE_KINDS.has(ix.kind))) out.push("closeAccount");
  if (policy.blockTokenApprovals && any((ix) => ix.kind === "tokenApprove")) out.push("tokenApproval");
  if (policy.blockTokenBurns && any((ix) => ix.kind === "tokenBurn")) out.push("tokenBurn");
  if (policy.maxOutflow < ownedOutflow) out.push("outflowCap");
  if (!rentOk) out.push("rentFloor");
  return { rules: out, ownedOutflow, signerOutflow };
}

const leanStr = (s) => `"${s}"`; // inputs are Base58 only
const leanOpt = (v, f = leanStr) => (v === null ? "none" : `some ${f(v)}`);

export function buildFirewallLeanSnippet(policy, ctx, allowed) {
  const b = (v) => (v ? "true" : "false");
  const ixLines = ctx.instructions.map(
    (ix) =>
      `    { programId := ${leanStr(ix.programId)}, kind := .${ix.kind}, source := ${leanOpt(ix.source)},\n` +
      `      controllers := [${ix.controllers.map(leanStr).join(", ")}], unresolved := ${b(ix.unresolved)}, lamports := ${leanOpt(ix.lamports, String)} }`
  );
  const lines = [
    "import AgentGuard",
    "",
    "open AgentGuard.Firewall",
    "",
    "-- Auto-generated by @leansvm/agent-guard firewall. Kernel-checks the verdict on the classified model;",
    "-- the byte decoding and classification that produced this model ran in JS.",
    "def firewallPolicy : FirewallPolicy :=",
    `  { maxOutflowLamports := ${policy.maxOutflow}, minRentFloorLamports := ${policy.minRentFloor},`,
    `    allowedPrograms := [${policy.allowedPrograms.map(leanStr).join(", ")}],`,
    `    enforceAllowlist := ${b(policy.enforceAllowlist)}, blockAuthorityChanges := ${b(policy.blockAuthorityChanges)},`,
    `    blockAuthorityInit := ${b(policy.blockAuthorityInit)}, blockProgramUpgrades := ${b(policy.blockProgramUpgrades)},`,
    `    blockCloseAccount := ${b(policy.blockCloseAccount)}, blockTokenApprovals := ${b(policy.blockTokenApprovals)},`,
    `    blockTokenBurns := ${b(policy.blockTokenBurns)}, blockUnresolvedAlt := ${b(policy.blockUnresolvedAlt)} }`,
    "",
    "def firewallTx : DecodedTx :=",
    `  { signer := ${leanStr(ctx.signer)}, owned := [${ctx.owned.map(leanStr).join(", ")}],`,
    `    signerBalance := ${leanOpt(ctx.signerBalance, String)}, altResolved := ${b(ctx.altResolved)},`,
    `    instructions := [`,
    ixLines.join(",\n"),
    "    ] }",
    "",
    `example : evalFirewall firewallPolicy firewallTx = ${b(allowed)} := by decide`,
  ];
  if (allowed) {
    lines.push(
      "",
      "example : ownedOutflow firewallTx ≤ firewallPolicy.maxOutflowLamports :=",
      "  (allowed_outflow_within_cap firewallPolicy firewallTx (by decide)).1"
    );
  }
  return lines.join("\n") + "\n";
}

const PROVEN =
  "AgentGuard.WireFormat proves compact-u16 round-trip and canonical encoding, version dispatch, and lookup index bounds. AgentGuard.Firewall proves, for the classified model: durable nonce plus an authority operation or upgrade is always blocked, unknown discriminants are always blocked, unlisted programs are blocked with the allowlist on, authority changes and initialisations are blocked when their flags are on, every allowed debit touching a tracked account has a known amount within the cap, allowed transactions keep tracked outflow within the cap and the signer above the rent floor, and adding instructions never unblocks a transaction. Lean 4.36.0, no sorry, axioms propext, Classical.choice, Quot.sound.";
const TRUSTED =
  "The JS byte decoder and classifier (tested against the Lean definitions, @solana/web3.js-recorded fixtures and real mainnet transactions, not proven). Caller-supplied signerBalanceLamports, debitBounds and lookup table contents. Inner (CPI) instructions are not seen. The token-unit caps per mint (tokenOutflow), the fee cap (feeCap) and the Allocate/Assign check on protected accounts (signerAccountReshape) are JS-only checks: tested, not proved, and not part of the Lean snippet.";

const blocked = (errors) => ({
  ok: false,
  verdict: "block",
  inputError: true,
  summary: `Rejected before policy evaluation: ${errors.length} input error(s).`,
  errors,
});

/**
 * Decode a serialized transaction and check its top-level instructions against the policy.
 * Never returns "safe": the best verdict is "no_top_level_violation".
 */
export function evaluateTxFirewall(input) {
  const v = validateFirewallInput(input);
  if (!v.ok) return blocked(v.errors);
  const { policy, addressLookupTables, trackedAccounts, signerBalance, debitBounds } = v.value;

  let decoded;
  try {
    decoded = decodeSolanaTransaction(decodeTxString(v.value.transaction, v.value.encoding), { addressLookupTables });
  } catch (err) {
    if (err instanceof TxDecodeError) return blocked([`malformed transaction: ${err.message}`]);
    throw err;
  }

  const signers = decoded.staticAccountKeys.slice(0, decoded.header.numRequiredSignatures);
  const signer = v.value.signer ?? decoded.staticAccountKeys[0];
  if (!signers.includes(signer)) return blocked([`signer ${signer} does not sign this transaction`]);

  // With no signer named, every signer of the message is protected, not only the fee payer.
  const trackedSet = new Set([signer, ...(v.value.signer ? [] : signers), ...trackedAccounts]);
  const instructions = decoded.instructions.map((ix) => {
    const c = classifyInstruction(ix);
    // Split onto a tracked destination: its prior balance falls under the source's authorities.
    if (c.kind === "stakeSplit" && trackedSet.has(ix.accounts[1])) {
      c.lamports = null;
      c.detail.amountDependsOn = `the ${c.detail.amount ?? "split"} lamports from ${c.source} plus the prior balance of destination ${ix.accounts[1]}, which takes the source's authorities; pass debitBounds`;
    }
    // A caller bound replaces only an amount the decoder could not read from the bytes.
    const lamports = c.lamports === null && debitBounds.has(ix.index) ? debitBounds.get(ix.index) : c.lamports;
    return { ...ix, ...c, lamports, unresolved: ix.accounts.includes(null) };
  });
  // InitializeAccount on an account the signer created with plain CreateAccount(WithSeed), paying
  // the full rent for this token program, earlier in the same tx establishes no authority over
  // anything pre-existing. Prefund creation never qualifies: its account may already hold lamports.
  instructions.forEach((ix, i) => {
    if (ix.kind !== "tokenInitAccount" || ix.accounts[0] == null) return;
    const created = instructions.slice(0, i).some(
      (p) => p.source === signer && p.detail.created?.account === ix.accounts[0] && p.detail.created.owner === ix.programId && p.detail.created.fundsRent
    );
    if (created) ix.kind = "tokenInitCreatedAccount";
  });
  const ctx = {
    signer,
    owned: [...trackedSet].filter((a) => a !== signer),
    signerBalance,
    altResolved: decoded.altResolved,
    instructions: instructions.map(({ programId, kind, source, controllers, unresolved, lamports }) => ({
      programId, kind, source: source ?? null, controllers, unresolved, lamports,
    })),
  };
  const lean = firewallViolations(policy, ctx);
  const { ownedOutflow, signerOutflow } = lean;
  const extra = extraViolations(policy, {
    instructions, protectedSet: trackedSet, signer, feePayer: decoded.staticAccountKeys[0],
    signatureCount: decoded.signatureCount, signerBalance, signerOutflow,
  });
  const rules = [...lean.rules, ...extra.rules];
  const ok = rules.length === 0;
  const tracked = [signer, ...ctx.owned];
  const str = (n) => (n === null ? null : n.toString());

  const otherAccountOutflows = instructions
    .filter((ix) => DEBIT_KINDS.has(ix.kind) && ix.source != null && !tracked.includes(ix.source))
    .map((ix) => ({ index: ix.index, account: ix.source, lamports: str(ix.lamports) }));
  const needsDebitBounds = instructions
    .filter((ix) => DEBIT_KINDS.has(ix.kind) && ix.lamports === null)
    .map((ix) => ({ index: ix.index, kind: ix.kind, account: ix.source ?? null, needs: ix.detail.amountDependsOn }));

  return {
    ok,
    verdict: ok ? "no_top_level_violation" : "block",
    summary: ok
      ? "No policy violation found in top-level instructions; CPI inner instructions are not inspected."
      : `Blocked by ${rules.length} firewall rule(s) in top-level instructions.`,
    version: decoded.version,
    signatureCount: decoded.signatureCount,
    signer,
    trackedAccounts: tracked,
    isDurableNonceTx: instructions[0]?.kind === "advanceNonce",
    altResolved: decoded.altResolved,
    resolvedAccountCount: decoded.accountKeys.filter((k) => k !== null).length,
    accountCount: decoded.accountKeys.length,
    signerLamportOutflow: signerOutflow.toString(),
    trackedLamportOutflow: ownedOutflow.toString(),
    otherAccountOutflows,
    needsDebitBounds,
    tokenOutflows: extra.tokenOutflows,
    feeLamports: extra.fee.toString(),
    instructions: instructions.map((ix) => {
      const flags = [];
      if (DEBIT_KINDS.has(ix.kind)) flags.push("lamport_debit");
      if (AUTHORITY_KINDS.has(ix.kind)) flags.push("authority_change");
      if (AUTHORITY_INIT_KINDS.has(ix.kind)) flags.push("authority_init");
      if (UPGRADE_KINDS.has(ix.kind)) flags.push("program_upgrade");
      if (CLOSE_KINDS.has(ix.kind)) flags.push("close_or_sweep");
      if (ix.kind === "advanceNonce") flags.push(ix.index === 0 ? "durable_nonce" : "advance_nonce_not_first");
      if (ix.kind === "tokenApprove") flags.push("token_approval");
      if (ix.kind === "tokenBurn") flags.push("token_burn");
      if (ix.kind === "unknownDiscriminant") flags.push("unknown_discriminant");
      if (ix.kind === "opaqueProgram") flags.push("cpi_not_inspected");
      if (ix.unresolved) flags.push("unresolved_accounts");
      return {
        index: ix.index,
        programId: ix.programId,
        kind: ix.kind,
        sourceAccount: ix.source ?? null,
        controllers: ix.controllers,
        lamportsOut: str(ix.lamports),
        accounts: ix.accounts,
        flags,
        detail: ix.detail,
      };
    }),
    violations: rules.map((rule) => ({ rule, severity: "block", ...RULES[rule] })),
    policy: (({ maxOutflow, minRentFloor, maxFee, tokenCaps, ...rest }) => ({
      ...rest,
      maxTotalOutflowLamports: maxOutflow.toString(),
      minRentFloorLamports: minRentFloor.toString(),
      maxFeeLamports: maxFee.toString(),
      tokenOutflowCaps: Object.fromEntries([...tokenCaps].map(([m, c]) => [m, c.toString()])),
    }))(policy),
    // The snippet kernel-checks the Lean rules only; the JS-only rules above are not in it.
    leanSnippet: buildFirewallLeanSnippet(policy, ctx, lean.rules.length === 0),
    proven: PROVEN,
    trusted: TRUSTED,
  };
}
