/**
 * @leansvm/agent-guard
 * Pure ESM runtime (Node 24 + Cloudflare Workers compatible, zero external deps).
 * Mirrors the formally proven Lean 4 theorems in AgentGuard/*.lean using exact BigInt arithmetic.
 */

export const PACKAGE_META = Object.freeze({
  name: "@leansvm/agent-guard",
  version: "0.3.0",
  leanToolchain: "leanprover/lean4:v4.36.0",
  leanLibrary: "AgentGuard",
  sorryCount: 0,
  customAxiomCount: 0,
});

export const RENT_EXEMPT_MIN_LAMPORTS = 890880n;

export const INVARIANTS = Object.freeze([
  // AgentGuard.MoneyMath (12 theorems)
  {
    id: "floor_share_mul_le",
    theorem: "AgentGuard.MoneyMath.floor_share_mul_le",
    shortName: "floor_share_mul_le",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "A recipient's floor share scaled back by totalWeight never exceeds pool * weight.",
    statement: "totalWeight > 0 → floorShare pool weight totalWeight * totalWeight ≤ pool * weight",
  },
  {
    id: "floor_share_le_pool",
    theorem: "AgentGuard.MoneyMath.floor_share_le_pool",
    shortName: "floor_share_le_pool",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "Any single recipient share with weight <= totalWeight is bounded above by the distributable pool.",
    statement: "totalWeight > 0 → weight ≤ totalWeight → floorShare pool weight totalWeight ≤ pool",
  },
  {
    id: "sum_floor_shares_mul_le",
    theorem: "AgentGuard.MoneyMath.sum_floor_shares_mul_le",
    shortName: "sum_floor_shares_mul_le",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "The scaled sum of all floor shares is bounded by pool * sum(weights).",
    statement: "totalWeight > 0 → sumList (floorPayouts pool weights totalWeight) * totalWeight ≤ pool * sumList weights",
  },
  {
    id: "sum_floor_shares_le_pool",
    theorem: "AgentGuard.MoneyMath.sum_floor_shares_le_pool",
    shortName: "sum_floor_shares_le_pool",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "The total of all integer floor payouts across recipients never exceeds the distributable pool.",
    statement: "totalWeight > 0 → sumList weights ≤ totalWeight → sumList (floorPayouts pool weights totalWeight) ≤ pool",
  },
  {
    id: "lamport_split_conserved",
    theorem: "AgentGuard.MoneyMath.lamport_split_conserved",
    shortName: "lamport_split_conserved",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "Total floor payouts plus retained vault carry equals the exact distributable lamport pool.",
    statement: "totalWeight > 0 → sumList weights ≤ totalWeight → sumList (floorPayouts pool weights totalWeight) + carryLamports pool weights totalWeight = pool",
  },
  {
    id: "carry_bounded_by_pool",
    theorem: "AgentGuard.MoneyMath.carry_bounded_by_pool",
    shortName: "carry_bounded_by_pool",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "Retained floor-rounding carry never exceeds the pool balance.",
    statement: "carryLamports pool weights totalWeight ≤ pool",
  },
  {
    id: "bps_fee_bounded",
    theorem: "AgentGuard.MoneyMath.bps_fee_bounded",
    shortName: "bps_fee_bounded",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "A basis-point fee with bps <= 10000 never exceeds the base lamport amount.",
    statement: "bps ≤ 10000 → bpsFee amount bps ≤ amount",
  },
  {
    id: "bps_fee_plus_net",
    theorem: "AgentGuard.MoneyMath.bps_fee_plus_net",
    shortName: "bps_fee_plus_net",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "Deducted basis-point fee plus net payout reconstructs the exact original amount.",
    statement: "bps ≤ 10000 → bpsFee amount bps + bpsNet amount bps = amount",
  },
  {
    id: "bps_fee_zero",
    theorem: "AgentGuard.MoneyMath.bps_fee_zero",
    shortName: "bps_fee_zero",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "A 0 bps fee always deducts 0 lamports.",
    statement: "bpsFee amount 0 = 0",
  },
  {
    id: "bps_fee_full",
    theorem: "AgentGuard.MoneyMath.bps_fee_full",
    shortName: "bps_fee_full",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "A 10000 bps (100%) fee equals the full base amount with zero rounding drift.",
    statement: "bpsFee amount 10000 = amount",
  },
  {
    id: "reserve_floor_preserved",
    theorem: "AgentGuard.MoneyMath.reserve_floor_preserved",
    shortName: "reserve_floor_preserved",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "Withdrawing amount guarded by balance >= reserve + amount preserves the SOL gas reserve floor.",
    statement: "balance ≥ reserve + amount → withdrawLamports balance amount ≥ reserve",
  },
  {
    id: "reserve_withdrawal_conserved",
    theorem: "AgentGuard.MoneyMath.reserve_withdrawal_conserved",
    shortName: "reserve_withdrawal_conserved",
    module: "AgentGuard.MoneyMath",
    category: "money-math",
    summary: "Remaining balance after a guarded withdrawal plus withdrawn lamports equals the starting balance.",
    statement: "balance ≥ reserve + amount → withdrawLamports balance amount + amount = balance",
  },

  // AgentGuard.Slippage (6 theorems)
  {
    id: "abs_diff_self",
    theorem: "AgentGuard.Slippage.abs_diff_self",
    shortName: "abs_diff_self",
    module: "AgentGuard.Slippage",
    category: "slippage",
    summary: "Identical quoted and pool prices have zero deviation.",
    statement: "absDiff a a = 0",
  },
  {
    id: "abs_diff_symm",
    theorem: "AgentGuard.Slippage.abs_diff_symm",
    shortName: "abs_diff_symm",
    module: "AgentGuard.Slippage",
    category: "slippage",
    summary: "Price deviation is symmetric whether quoted price is above or below the pool price.",
    statement: "absDiff a b = absDiff b a",
  },
  {
    id: "slippage_equal_prices_accepted",
    theorem: "AgentGuard.Slippage.slippage_equal_prices_accepted",
    shortName: "slippage_equal_prices_accepted",
    module: "AgentGuard.Slippage",
    category: "slippage",
    summary: "Any non-zero pool price matching the quoted price passes the slippage check for any maxBps.",
    statement: "poolPrice > 0 → withinSlippage poolPrice poolPrice maxBps",
  },
  {
    id: "slippage_guard_sound",
    theorem: "AgentGuard.Slippage.slippage_guard_sound",
    shortName: "slippage_guard_sound",
    module: "AgentGuard.Slippage",
    category: "slippage",
    summary: "The boolean integer-bps slippage guard returns true if and only if the formal slippage invariant holds.",
    statement: "checkSlippageBps quotedPrice poolPrice maxBps = true ↔ withinSlippage quotedPrice poolPrice maxBps",
  },
  {
    id: "slippage_guard_rejects_excess",
    theorem: "AgentGuard.Slippage.slippage_guard_rejects_excess",
    shortName: "slippage_guard_rejects_excess",
    module: "AgentGuard.Slippage",
    category: "slippage",
    summary: "Routes whose price deviation exceeds poolPrice * maxBps / 10000 are rejected.",
    statement: "absDiff quotedPrice poolPrice * 10000 > poolPrice * maxBps → checkSlippageBps quotedPrice poolPrice maxBps = false",
  },
  {
    id: "slippage_guard_rejects_zero_pool",
    theorem: "AgentGuard.Slippage.slippage_guard_rejects_zero_pool",
    shortName: "slippage_guard_rejects_zero_pool",
    module: "AgentGuard.Slippage",
    category: "slippage",
    summary: "A zero pool price is unconditionally rejected to block divide-by-zero and empty-oracle routes.",
    statement: "checkSlippageBps quotedPrice 0 maxBps = false",
  },

  // AgentGuard.Lease (5 theorems)
  {
    id: "lease_lock_monotonic",
    theorem: "AgentGuard.Lease.lease_lock_monotonic",
    shortName: "lease_lock_monotonic",
    module: "AgentGuard.Lease",
    category: "lease",
    summary: "Acquiring an expired lease with positive duration strictly advances leaseUntil.",
    statement: "canAcquireLease now oldLeaseUntil → duration > 0 → (acquireLease holder now duration).leaseUntil > oldLeaseUntil",
  },
  {
    id: "lease_prevents_concurrent_acquire",
    theorem: "AgentGuard.Lease.lease_prevents_concurrent_acquire",
    shortName: "lease_prevents_concurrent_acquire",
    module: "AgentGuard.Lease",
    category: "lease",
    summary: "No second worker can acquire the lease while timestamp t lies strictly inside the active window.",
    statement: "t < (acquireLease holder now duration).leaseUntil → ¬ canAcquireLease t (acquireLease holder now duration).leaseUntil",
  },
  {
    id: "lease_reacquirable_after_expiry",
    theorem: "AgentGuard.Lease.lease_reacquirable_after_expiry",
    shortName: "lease_reacquirable_after_expiry",
    module: "AgentGuard.Lease",
    category: "lease",
    summary: "After a worker crashes and the lease expires, the next run can safely reacquire the lock.",
    statement: "t ≥ (acquireLease holder now duration).leaseUntil → canAcquireLease t (acquireLease holder now duration).leaseUntil",
  },
  {
    id: "intent_before_sign_unique",
    theorem: "AgentGuard.Lease.intent_before_sign_unique",
    shortName: "intent_before_sign_unique",
    module: "AgentGuard.Lease",
    category: "lease",
    summary: "Once an intent nonce is recorded before signing, that nonce can never be settled a second time.",
    statement: "¬ canSettleIntent (recordIntent ledger nonce) nonce",
  },
  {
    id: "intent_settle_preserves_settled",
    theorem: "AgentGuard.Lease.intent_settle_preserves_settled",
    shortName: "intent_settle_preserves_settled",
    module: "AgentGuard.Lease",
    category: "lease",
    summary: "Recording a new intent nonce preserves replay protection for every previously settled nonce.",
    statement: "prev ∈ ledger.settledNonces → ¬ canSettleIntent (recordIntent ledger nonce) prev",
  },

  // AgentGuard.Transaction (7 theorems)
  {
    id: "payout_meets_rent_floor",
    theorem: "AgentGuard.Transaction.payout_meets_rent_floor",
    shortName: "payout_meets_rent_floor",
    module: "AgentGuard.Transaction",
    category: "transaction",
    summary: "Any payout satisfying the configured rent floor meets Solana's 890880-lamport rent-exempt minimum.",
    statement: "meetsRentFloor amount rentFloor → amount ≥ 890880",
  },
  {
    id: "tx_cap_enforced",
    theorem: "AgentGuard.Transaction.tx_cap_enforced",
    shortName: "tx_cap_enforced",
    module: "AgentGuard.Transaction",
    category: "transaction",
    summary: "A policy-safe transaction intent never exceeds the single-transaction lamport cap.",
    statement: "txPolicySafe policy intent → intent.amountLamports ≤ policy.maxTxLamports",
  },
  {
    id: "allowlist_program_permitted",
    theorem: "AgentGuard.Transaction.allowlist_program_permitted",
    shortName: "allowlist_program_permitted",
    module: "AgentGuard.Transaction",
    category: "transaction",
    summary: "A policy-safe transaction invokes only a program ID present in the policy allowlist.",
    statement: "txPolicySafe policy intent → intent.programId ∈ policy.allowedPrograms",
  },
  {
    id: "withdraw_destination_locked",
    theorem: "AgentGuard.Transaction.withdraw_destination_locked",
    shortName: "withdraw_destination_locked",
    module: "AgentGuard.Transaction",
    category: "transaction",
    summary: "A policy-safe withdrawal targets only the locked policy destination address.",
    statement: "txPolicySafe policy intent → intent.dest = policy.withdrawTo",
  },
  {
    id: "tx_policy_all_safe",
    theorem: "AgentGuard.Transaction.tx_policy_all_safe",
    shortName: "tx_policy_all_safe",
    module: "AgentGuard.Transaction",
    category: "transaction",
    summary: "The executable pre-sign policy checker returns true if and only if all four transaction guardrails hold.",
    statement: "checkTxPolicy policy intent = true ↔ txPolicySafe policy intent",
  },
  {
    id: "tx_policy_rejects_below_rent",
    theorem: "AgentGuard.Transaction.tx_policy_rejects_below_rent",
    shortName: "tx_policy_rejects_below_rent",
    module: "AgentGuard.Transaction",
    category: "transaction",
    summary: "Any payout strictly below 890880 lamports is rejected by the pre-sign transaction checker.",
    statement: "intent.amountLamports < 890880 → checkTxPolicy policy intent = false",
  },
  {
    id: "tx_policy_rejects_over_cap",
    theorem: "AgentGuard.Transaction.tx_policy_rejects_over_cap",
    shortName: "tx_policy_rejects_over_cap",
    module: "AgentGuard.Transaction",
    category: "transaction",
    summary: "Any payout exceeding maxTxLamports is rejected by the pre-sign transaction checker.",
    statement: "intent.amountLamports > policy.maxTxLamports → checkTxPolicy policy intent = false",
  },

  // AgentGuard.Reconciliation (5 theorems)
  {
    id: "books_balance_exact",
    theorem: "AgentGuard.Reconciliation.books_balance_exact",
    shortName: "books_balance_exact",
    module: "AgentGuard.Reconciliation",
    category: "reconciliation",
    summary: "Paid lines plus derived carry plus gas reserve equals claimed protocol revenue.",
    statement: "reserve + paidLines ≤ claimed → paidLines + derivedCarry claimed reserve paidLines + reserve = claimed",
  },
  {
    id: "payer_own_sol_preserved",
    theorem: "AgentGuard.Reconciliation.payer_own_sol_preserved",
    shortName: "payer_own_sol_preserved",
    module: "AgentGuard.Reconciliation",
    category: "reconciliation",
    summary: "Disbursing paid lines from claimed revenue preserves the payer wallet's own SOL and gas reserve untouched.",
    statement: "reserve + paidLines ≤ claimed → walletAfterPayouts payerOwn claimed paidLines = payerOwn + reserve + derivedCarry claimed reserve paidLines ∧ walletAfterPayouts payerOwn claimed paidLines ≥ payerOwn + reserve",
  },
  {
    id: "zero_paid_keeps_full_carry",
    theorem: "AgentGuard.Reconciliation.zero_paid_keeps_full_carry",
    shortName: "zero_paid_keeps_full_carry",
    module: "AgentGuard.Reconciliation",
    category: "reconciliation",
    summary: "Before any payouts settle, derived carry equals the full distributable amount (claimed minus reserve).",
    statement: "reserve ≤ claimed → derivedCarry claimed reserve 0 = claimed - reserve ∧ derivedCarry claimed reserve 0 + reserve = claimed",
  },
  {
    id: "incremental_payout_preserves_books",
    theorem: "AgentGuard.Reconciliation.incremental_payout_preserves_books",
    shortName: "incremental_payout_preserves_books",
    module: "AgentGuard.Reconciliation",
    category: "reconciliation",
    summary: "Recording an incremental payout delta reduces derived carry by delta while keeping books balanced.",
    statement: "reserve + paidLines + delta ≤ claimed → derivedCarry claimed reserve (paidLines + delta) + delta = derivedCarry claimed reserve paidLines ∧ (paidLines + delta) + derivedCarry claimed reserve (paidLines + delta) + reserve = claimed",
  },
  {
    id: "derived_carry_le_distributable",
    theorem: "AgentGuard.Reconciliation.derived_carry_le_distributable",
    shortName: "derived_carry_le_distributable",
    module: "AgentGuard.Reconciliation",
    category: "reconciliation",
    summary: "Derived carry never exceeds claimed revenue minus the gas reserve.",
    statement: "derivedCarry claimed reserve paidLines ≤ claimed - reserve",
  },

  // AgentGuard.WireFormat (4 theorems)
  ...[
    ["compact_u16_roundtrip", "Every length up to 65535 survives compact-u16 encode then decode, whatever bytes follow.", "n ≤ 65535 → decodeCompactU16 (encodeCompactU16 n ++ rest) = some (n, (encodeCompactU16 n).length)"],
    ["compact_u16_canonical", "Any compact-u16 prefix the decoder accepts is the unique encoding of its value, which fits in u16.", "decodeCompactU16 bs = some (n, len) → bs.take len = encodeCompactU16 n ∧ n ≤ 65535"],
    ["message_version_dispatch_sound", "High bit clear means legacy, 0x80 means v0, every other versioned prefix (including version 1) is rejected.", "(parseMsgVersion b0 = some .legacy ↔ b0 < 128) ∧ (parseMsgVersion b0 = some .v0 ↔ b0 = 128) ∧ (parseMsgVersion b0 = none ↔ 128 < b0)"],
    ["alt_index_bounds_sound", "Account indexes resolve only inside static plus lookup-table keys, and static keys keep their positions.", "(resolveAccountKey s l i = none ↔ s.length + l.length ≤ i) ∧ (i < s.length → resolveAccountKey s l i = s[i]?)"],
  ].map(([shortName, summary, statement]) => ({
    id: shortName,
    theorem: `AgentGuard.WireFormat.${shortName}`,
    shortName,
    module: "AgentGuard.WireFormat",
    category: "wire-format",
    summary,
    statement,
  })),

  // AgentGuard.Firewall (7 theorems)
  ...[
    ["durable_nonce_with_admin_blocked", "A transaction with AdvanceNonceAccount plus any authority change, authority initialisation or program upgrade is never allowed, under every policy.", "(∃ ix ∈ tx.instructions, ix.kind = .advanceNonce) → (∃ ix ∈ tx.instructions, ix.kind ∈ authorityChangeKinds ∨ ix.kind ∈ authorityInitKinds ∨ ix.kind = .programUpgrade) → evalFirewall p tx = false"],
    ["unknown_discriminant_blocked", "An unrecognised or malformed instruction for a recognised program is never allowed (fail closed).", "ix ∈ tx.instructions → ix.kind = .unknownDiscriminant → evalFirewall p tx = false"],
    ["unlisted_program_blocked", "With the allowlist on (the default), one top-level call to an unlisted program blocks the transaction.", "p.enforceAllowlist = true → ix ∈ tx.instructions → ix.programId ∉ p.allowedPrograms → evalFirewall p tx = false"],
    ["authority_operations_blocked", "With the authority flags on (the default), any instruction that replaces, removes or establishes an authority blocks the transaction.", "ix ∈ tx.instructions → (p.blockAuthorityChanges = true ∧ ix.kind ∈ authorityChangeKinds) ∨ (p.blockAuthorityInit = true ∧ ix.kind ∈ authorityInitKinds) → evalFirewall p tx = false"],
    ["allowed_outflow_within_cap", "An allowed transaction debits at most the cap from tracked accounts and leaves the signer at or above the rent floor.", "evalFirewall p tx = true → ownedOutflow tx ≤ p.maxOutflowLamports ∧ (∀ b, tx.signerBalance = some b → signerOutflow tx + 890880 ≤ b ∧ signerOutflow tx + p.minRentFloorLamports ≤ b) ∧ (tx.signerBalance = none → signerOutflow tx = 0)"],
    ["allowed_debit_within_cap", "In an allowed transaction every modelled debit touching a tracked account (as source or controller) carries an amount within the cap, read from the bytes or from caller-trusted debitBounds; state-dependent debits block unless bounded. It does not prove the classifier finds every debit or that bounds cover real balances.", "evalFirewall p tx = true → ix ∈ tx.instructions → ix.kind ∈ debitKinds → ((∃ s, ix.source = some s ∧ s ∈ trackedAccounts tx) ∨ ∃ c ∈ ix.controllers, c ∈ trackedAccounts tx) → ∃ n, ix.lamports = some n ∧ n ≤ p.maxOutflowLamports"],
    ["adding_instructions_never_unblocks", "If a transaction is allowed, so is any sub-list of its instructions; adding instructions never turns a block into an allow.", "ixs.Sublist tx.instructions → evalFirewall p tx = true → evalFirewall p { tx with instructions := ixs } = true"],
  ].map(([shortName, summary, statement]) => ({
    id: shortName,
    theorem: `AgentGuard.Firewall.${shortName}`,
    shortName,
    module: "AgentGuard.Firewall",
    category: "firewall",
    summary,
    statement,
  })),
]);

export {
  decodeSolanaTransaction,
  decodeAddressLookupTable,
  decodeTxString,
  classifyInstruction,
  encodeCompactU16,
  decodeCompactU16,
  parseMsgVersion,
  TxDecodeError,
} from "./tx-decoder.mjs";
export { validateFirewallInput, FIREWALL_DEFAULT_POLICY, FIREWALL_LIMITS } from "./firewall-validate.mjs";
export { evaluateTxFirewall, firewallViolations, buildFirewallLeanSnippet } from "./firewall.mjs";

/**
 * Safely parse a non-negative integer into BigInt.
 * Returns { ok: true, value: BigInt } or { ok: false, error: string }.
 */
function parseNonNegBigInt(raw, label) {
  if (typeof raw === "bigint") {
    if (raw < 0n) return { ok: false, error: `${label} must be non-negative (got ${raw})` };
    return { ok: true, value: raw };
  }
  if (typeof raw === "number") {
    if (!Number.isFinite(raw) || !Number.isInteger(raw)) {
      return { ok: false, error: `${label} must be an exact integer (got ${raw})` };
    }
    if (raw < 0) return { ok: false, error: `${label} must be non-negative (got ${raw})` };
    return { ok: true, value: BigInt(raw) };
  }
  if (typeof raw === "string" && /^\d+$/.test(raw.trim())) {
    return { ok: true, value: BigInt(raw.trim()) };
  }
  return { ok: false, error: `${label} must be a non-negative integer (got ${String(raw)})` };
}

/**
 * Evaluate the dual-source integer basis-point slippage guard.
 */
export function checkSlippageGuard({ quotedPrice, poolPrice, maxSlippageBps }) {
  const q = parseNonNegBigInt(quotedPrice, "quotedPrice");
  const p = parseNonNegBigInt(poolPrice, "poolPrice");
  const m = parseNonNegBigInt(maxSlippageBps, "maxSlippageBps");

  if (!q.ok || !p.ok || !m.ok) {
    const detail = [q.error, p.error, m.error].filter(Boolean).join("; ");
    return {
      id: "slippage_guard_sound",
      theorem: "AgentGuard.Slippage.slippage_guard_sound",
      passed: false,
      detail,
      metrics: null,
    };
  }

  const diff = q.value >= p.value ? q.value - p.value : p.value - q.value;
  const lhs = diff * 10000n;
  const rhs = p.value * m.value;
  const passed = p.value > 0n && lhs <= rhs;
  const actualBps = p.value > 0n ? (lhs / p.value).toString() : "inf";

  const detail =
    p.value === 0n
      ? "Rejected: poolPrice is 0 (blocked by slippage_guard_rejects_zero_pool)."
      : passed
        ? `Accepted: |${q.value} - ${p.value}| * 10000 = ${lhs} <= ${p.value} * ${m.value} = ${rhs} (~${actualBps} bps <= ${m.value} bps).`
        : `Rejected: |${q.value} - ${p.value}| * 10000 = ${lhs} > ${p.value} * ${m.value} = ${rhs} (~${actualBps} bps > ${m.value} bps).`;

  return {
    id: "slippage_guard_sound",
    theorem: "AgentGuard.Slippage.slippage_guard_sound",
    passed,
    detail,
    metrics: {
      quotedPrice: q.value.toString(),
      poolPrice: p.value.toString(),
      maxSlippageBps: m.value.toString(),
      absDiff: diff.toString(),
      lhs: lhs.toString(),
      rhs: rhs.toString(),
    },
  };
}

/**
 * Build a valid Lean 4 verification snippet for the evaluated money-math parameters.
 * When `ok` is true, every concrete obligation compiles cleanly against `AgentGuard` with zero `sorry`.
 * When `ok` is false, failed invariants are clearly reported as commented kernel rejections.
 */
function buildLeanSnippet({
  ok,
  pool,
  weights,
  totalWeight,
  reserve,
  balance,
  feeBps,
  quotedPrice,
  poolPrice,
  maxSlippageBps,
  nowSec,
  leaseUntilSec,
  leaseDurationSec,
  checks,
}) {
  const byId = Object.fromEntries(checks.map((c) => [c.id, c]));
  const weightList = `[${weights.map((w) => w.toString()).join(", ")}]`;

  const lines = [
    "import AgentGuard",
    "",
    "open AgentGuard.MoneyMath AgentGuard.Slippage AgentGuard.Lease",
    "",
    `-- Auto-generated by @leansvm/agent-guard (status: ${ok ? "VERIFIED" : "REJECTED"})`,
  ];

  if (byId.lamport_split_conserved?.passed) {
    lines.push(
      `example : sumList (floorPayouts ${pool} ${weightList} ${totalWeight}) + carryLamports ${pool} ${weightList} ${totalWeight} = ${pool} :=`,
      `  lamport_split_conserved ${pool} ${totalWeight} ${weightList} (by decide) (by decide)`,
      ""
    );
  } else {
    lines.push(
      `-- VIOLATION (AgentGuard.MoneyMath.lamport_split_conserved): ${byId.lamport_split_conserved?.detail ?? "failed"}`,
      ""
    );
  }

  if (byId.bps_fee_bounded?.passed) {
    lines.push(
      `example : bpsFee ${pool} ${feeBps} ≤ ${pool} ∧ bpsFee ${pool} ${feeBps} + bpsNet ${pool} ${feeBps} = ${pool} :=`,
      `  ⟨bps_fee_bounded ${pool} ${feeBps} (by decide), bps_fee_plus_net ${pool} ${feeBps} (by decide)⟩`,
      ""
    );
  } else {
    lines.push(
      `-- VIOLATION (AgentGuard.MoneyMath.bps_fee_bounded): ${byId.bps_fee_bounded?.detail ?? "failed"}`,
      ""
    );
  }

  if (byId.reserve_floor_preserved?.passed) {
    lines.push(
      `example : withdrawLamports ${balance} ${pool} ≥ ${reserve} :=`,
      `  reserve_floor_preserved ${balance} ${reserve} ${pool} (by decide)`,
      ""
    );
  } else {
    lines.push(
      `-- VIOLATION (AgentGuard.MoneyMath.reserve_floor_preserved): ${byId.reserve_floor_preserved?.detail ?? "failed"}`,
      ""
    );
  }

  if (byId.slippage_guard_sound?.passed) {
    lines.push(
      `example : checkSlippageBps ${quotedPrice} ${poolPrice} ${maxSlippageBps} = true :=`,
      "  by decide",
      ""
    );
  } else {
    lines.push(
      `-- VIOLATION (AgentGuard.Slippage.slippage_guard_sound): ${byId.slippage_guard_sound?.detail ?? "failed"}`,
      ""
    );
  }

  if (byId.lease_lock_monotonic?.passed) {
    lines.push(
      `example : (acquireLease 1 ${nowSec} ${leaseDurationSec}).leaseUntil > ${leaseUntilSec} :=`,
      `  lease_lock_monotonic 1 ${nowSec} ${leaseUntilSec} ${leaseDurationSec} (by decide) (by decide)`
    );
  } else {
    lines.push(
      `-- VIOLATION (AgentGuard.Lease.lease_lock_monotonic): ${byId.lease_lock_monotonic?.detail ?? "failed"}`
    );
  }

  return lines.join("\n").trimEnd() + "\n";
}

/**
 * Evaluate all Solana AI-agent money-safety invariants deterministically in BigInt integer math.
 */
export function checkMoneyInvariants(input = {}) {
  const {
    poolLamports = 0n,
    weights = [],
    reserveLamports = 0n,
    walletBalanceLamports = 0n,
    feeBps = 0n,
    quotedPrice = 0n,
    poolPrice = 0n,
    maxSlippageBps = 0n,
    nowSec = 0n,
    leaseUntilSec = 0n,
    leaseDurationSec = 60n,
    settledNonces,
    intentNonce,
  } = input ?? {};

  const pool = parseNonNegBigInt(poolLamports, "poolLamports");
  const reserve = parseNonNegBigInt(reserveLamports, "reserveLamports");
  const balance = parseNonNegBigInt(walletBalanceLamports, "walletBalanceLamports");
  const bps = parseNonNegBigInt(feeBps, "feeBps");
  const now = parseNonNegBigInt(nowSec, "nowSec");
  const leaseUntil = parseNonNegBigInt(leaseUntilSec, "leaseUntilSec");
  const leaseDur = parseNonNegBigInt(leaseDurationSec, "leaseDurationSec");

  const checks = [];

  // 1. lamport_split_conserved
  let parsedWeights = [];
  let totalWeight = 0n;
  let payouts = [];
  let payoutSum = 0n;
  let carry = 0n;
  let weightError = null;

  if (!Array.isArray(weights) || weights.length === 0) {
    weightError = "weights must be a non-empty array of non-negative integers";
  } else {
    for (let i = 0; i < weights.length; i++) {
      const w = parseNonNegBigInt(weights[i], `weights[${i}]`);
      if (!w.ok) {
        weightError = w.error;
        break;
      }
      parsedWeights.push(w.value);
      totalWeight += w.value;
    }
    if (!weightError && totalWeight === 0n) {
      weightError = "sum(weights) must be greater than 0";
    }
  }

  if (!pool.ok || weightError) {
    checks.push({
      id: "lamport_split_conserved",
      theorem: "AgentGuard.MoneyMath.lamport_split_conserved",
      passed: false,
      detail: [pool.error, weightError].filter(Boolean).join("; "),
    });
  } else {
    payouts = parsedWeights.map((w) => (pool.value * w) / totalWeight);
    payoutSum = payouts.reduce((acc, v) => acc + v, 0n);
    carry = pool.value - payoutSum;
    const conserved = payoutSum <= pool.value && carry >= 0n && payoutSum + carry === pool.value;
    checks.push({
      id: "lamport_split_conserved",
      theorem: "AgentGuard.MoneyMath.lamport_split_conserved",
      passed: conserved,
      detail: `Distributed ${payoutSum} lamports across ${payouts.length} recipients (${payouts.map(String).join(", ")}) with ${carry} lamports floor carry; sum + carry = ${payoutSum + carry} === ${pool.value}.`,
    });
  }

  // 2. bps_fee_bounded
  let feeLamports = 0n;
  let netLamports = 0n;
  if (!pool.ok || !bps.ok) {
    checks.push({
      id: "bps_fee_bounded",
      theorem: "AgentGuard.MoneyMath.bps_fee_bounded",
      passed: false,
      detail: [pool.error, bps.error].filter(Boolean).join("; "),
    });
  } else if (bps.value > 10000n) {
    feeLamports = (pool.value * bps.value) / 10000n;
    checks.push({
      id: "bps_fee_bounded",
      theorem: "AgentGuard.MoneyMath.bps_fee_bounded",
      passed: false,
      detail: `Rejected: feeBps=${bps.value} exceeds 10000 bps (100%); computed fee ${feeLamports} exceeds pool ${pool.value}.`,
    });
  } else {
    feeLamports = (pool.value * bps.value) / 10000n;
    netLamports = pool.value - feeLamports;
    const passed = feeLamports <= pool.value && feeLamports + netLamports === pool.value;
    checks.push({
      id: "bps_fee_bounded",
      theorem: "AgentGuard.MoneyMath.bps_fee_bounded",
      passed,
      detail: `Fee ${feeLamports} lamports (${bps.value} bps) + net ${netLamports} lamports = ${pool.value} lamports.`,
    });
  }

  // 3. reserve_floor_preserved
  let remainingBalance = 0n;
  if (!pool.ok || !reserve.ok || !balance.ok) {
    checks.push({
      id: "reserve_floor_preserved",
      theorem: "AgentGuard.MoneyMath.reserve_floor_preserved",
      passed: false,
      detail: [balance.error, reserve.error, pool.error].filter(Boolean).join("; "),
    });
  } else {
    const required = reserve.value + pool.value;
    const passed = balance.value >= required;
    remainingBalance = balance.value >= pool.value ? balance.value - pool.value : 0n;
    checks.push({
      id: "reserve_floor_preserved",
      theorem: "AgentGuard.MoneyMath.reserve_floor_preserved",
      passed,
      detail: passed
        ? `Safe: wallet ${balance.value} - payout ${pool.value} = ${remainingBalance} >= reserve ${reserve.value}.`
        : `Rejected: wallet ${balance.value} < reserve ${reserve.value} + payout ${pool.value} (${required}); withdrawal would breach gas reserve floor.`,
    });
  }

  // 4. slippage_guard_sound
  const slippageCheck = checkSlippageGuard({ quotedPrice, poolPrice, maxSlippageBps });
  checks.push({
    id: slippageCheck.id,
    theorem: slippageCheck.theorem,
    passed: slippageCheck.passed,
    detail: slippageCheck.detail,
  });

  // 5. lease_lock_monotonic
  let newLeaseUntil = 0n;
  if (!now.ok || !leaseUntil.ok || !leaseDur.ok || leaseDur.value === 0n) {
    const durErr = leaseDur.ok && leaseDur.value === 0n ? "leaseDurationSec must be > 0" : leaseDur.error;
    checks.push({
      id: "lease_lock_monotonic",
      theorem: "AgentGuard.Lease.lease_lock_monotonic",
      passed: false,
      detail: [now.error, leaseUntil.error, durErr].filter(Boolean).join("; "),
    });
  } else {
    const canAcquire = now.value >= leaseUntil.value;
    newLeaseUntil = now.value + leaseDur.value;
    const monotonic = canAcquire && newLeaseUntil > leaseUntil.value;
    checks.push({
      id: "lease_lock_monotonic",
      theorem: "AgentGuard.Lease.lease_lock_monotonic",
      passed: monotonic,
      detail: monotonic
        ? `Lease acquired: now=${now.value} >= leaseUntil=${leaseUntil.value}; new leaseUntil=${newLeaseUntil}.`
        : `Rejected: lease still active (now=${now.value} < leaseUntil=${leaseUntil.value}, ${leaseUntil.value - now.value}s remaining).`,
    });
  }

  // 6. Optional intent_before_sign_unique check
  if (intentNonce !== undefined || settledNonces !== undefined) {
    const nonceParsed = parseNonNegBigInt(intentNonce, "intentNonce");
    const listOk = Array.isArray(settledNonces);
    if (!nonceParsed.ok || !listOk) {
      checks.push({
        id: "intent_before_sign_unique",
        theorem: "AgentGuard.Lease.intent_before_sign_unique",
        passed: false,
        detail: [
          nonceParsed.error,
          listOk ? null : "settledNonces must be an array of non-negative integers",
        ]
          .filter(Boolean)
          .join("; "),
      });
    } else {
      const settledSet = new Set();
      let listErr = null;
      for (let i = 0; i < settledNonces.length; i++) {
        const item = parseNonNegBigInt(settledNonces[i], `settledNonces[${i}]`);
        if (!item.ok) {
          listErr = item.error;
          break;
        }
        settledSet.add(item.value.toString());
      }
      if (listErr) {
        checks.push({
          id: "intent_before_sign_unique",
          theorem: "AgentGuard.Lease.intent_before_sign_unique",
          passed: false,
          detail: listErr,
        });
      } else {
        const isFresh = !settledSet.has(nonceParsed.value.toString());
        checks.push({
          id: "intent_before_sign_unique",
          theorem: "AgentGuard.Lease.intent_before_sign_unique",
          passed: isFresh,
          detail: isFresh
            ? `Nonce ${nonceParsed.value} is fresh and not present in ${settledSet.size} settled intents.`
            : `Rejected: nonce ${nonceParsed.value} was already settled; replay blocked.`,
        });
      }
    }
  }

  const ok = checks.every((c) => c.passed);

  const leanSnippet = buildLeanSnippet({
    ok,
    pool: pool.ok ? pool.value : 0n,
    weights: parsedWeights,
    totalWeight: totalWeight > 0n ? totalWeight : 1n,
    reserve: reserve.ok ? reserve.value : 0n,
    balance: balance.ok ? balance.value : 0n,
    feeBps: bps.ok ? bps.value : 0n,
    quotedPrice: slippageCheck.metrics?.quotedPrice ?? "0",
    poolPrice: slippageCheck.metrics?.poolPrice ?? "0",
    maxSlippageBps: slippageCheck.metrics?.maxSlippageBps ?? "0",
    nowSec: now.ok ? now.value : 0n,
    leaseUntilSec: leaseUntil.ok ? leaseUntil.value : 0n,
    leaseDurationSec: leaseDur.ok && leaseDur.value > 0n ? leaseDur.value : 60n,
    checks,
  });

  return {
    ok,
    checks,
    leanSnippet,
    metrics: {
      payouts: payouts.map((v) => v.toString()),
      payoutSum: payoutSum.toString(),
      carryLamports: carry.toString(),
      feeLamports: feeLamports.toString(),
      netLamports: netLamports.toString(),
      remainingBalance: remainingBalance.toString(),
      newLeaseUntil: newLeaseUntil.toString(),
    },
  };
}

export const DEMO_BUGGY_DIFFS = Object.freeze([
  {
    id: "float-lamport-overpay",
    title: "Floating-point lamport split overpays the distributable pool",
    summary:
      "AI-generated payout splitter uses Math.round on floating-point ratios. Splitting 5 lamports equally across 3 recipients rounds each share to 2 lamports (total 6 > 5), silently draining 1 lamport from the gas reserve on every cycle.",
    buggyCode: `export function splitLamports(poolLamports, weights) {
  const total = weights.reduce((a, b) => a + b, 0);
  // BUG: Math.round can sum above poolLamports!
  return weights.map((w) => Math.round(poolLamports * (w / total)));
}`,
    fixedCode: `export function splitLamports(poolLamports, weights) {
  const total = weights.reduce((a, b) => a + b, 0n);
  const payouts = weights.map((w) => (poolLamports * w) / total);
  const distributed = payouts.reduce((a, b) => a + b, 0n);
  const carry = poolLamports - distributed;
  return { payouts, carry };
}`,
    leanViolation:
      "counterexample: pool = 5, weights = [1, 1, 1], totalWeight = 3 -> roundShares sum = 6 > 5; violates sumList payouts ≤ pool",
    leanTheorem: "AgentGuard.MoneyMath.lamport_split_conserved",
    leanProof: `theorem lamport_split_conserved (pool totalWeight : Nat) (weights : List Nat)
    (hTot : totalWeight > 0) (hSum : sumList weights ≤ totalWeight) :
    sumList (floorPayouts pool weights totalWeight) + carryLamports pool weights totalWeight = pool := by
  unfold carryLamports
  have hLe := sum_floor_shares_le_pool pool totalWeight weights hTot hSum
  omega`,
    sampleInput: {
      poolLamports: 5,
      weights: [1, 1, 1],
      reserveLamports: 50000000,
      walletBalanceLamports: 100000000,
      feeBps: 250,
      quotedPrice: 1000000,
      poolPrice: 1001000,
      maxSlippageBps: 50,
      nowSec: 1700000100,
      leaseUntilSec: 1700000000,
    },
  },
  {
    id: "unchecked-bps-overflow",
    title: "Unchecked creator fee bps > 10000 drains vault balance",
    summary:
      "AI agent parses creatorFeeBps from an unvalidated config or tool argument without enforcing bps <= 10000. Setting bps = 12500 computes a 125% fee, overdrawing the treasury vault or underflowing net recipient payout.",
    buggyCode: `export function applyCreatorFee(amountLamports, creatorFeeBps) {
  // BUG: Missing upper bound check creatorFeeBps <= 10000n
  const fee = (amountLamports * BigInt(creatorFeeBps)) / 10000n;
  return { fee, net: amountLamports - fee };
}`,
    fixedCode: `export function applyCreatorFee(amountLamports, creatorFeeBps) {
  const bps = BigInt(creatorFeeBps);
  if (bps < 0n || bps > 10000n) {
    throw new RangeError("creatorFeeBps must satisfy 0 <= bps <= 10000");
  }
  const fee = (amountLamports * bps) / 10000n;
  return { fee, net: amountLamports - fee };
}`,
    leanViolation:
      "type mismatch / unsolved goal: bps = 12500 fails precondition `hBps : bps ≤ 10000` required by `bps_fee_bounded` (fee = 1250000 > amount = 1000000)",
    leanTheorem: "AgentGuard.MoneyMath.bps_fee_bounded",
    leanProof: `theorem bps_fee_bounded (amount bps : Nat) (hBps : bps ≤ 10000) :
    bpsFee amount bps ≤ amount := by
  unfold bpsFee
  have hMul : amount * bps ≤ amount * 10000 := Nat.mul_le_mul_left amount hBps
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hMul)`,
    sampleInput: {
      poolLamports: 1000000,
      weights: [50, 50],
      reserveLamports: 50000000,
      walletBalanceLamports: 100000000,
      feeBps: 12500,
      quotedPrice: 1000000,
      poolPrice: 1000000,
      maxSlippageBps: 50,
      nowSec: 1700000100,
      leaseUntilSec: 1700000000,
    },
  },
  {
    id: "gas-reserve-drain",
    title: "Unguarded treasury sweep drains SOL gas reserve to 0",
    summary:
      "AI payout cron transfers the entire wallet balance to fee shareholders without reserving lamports for future Solana priority fees and rent exemption, bricking the bot on the next claim.",
    buggyCode: `export function computeSweepAmount(walletBalanceLamports) {
  // BUG: Sweeps 100% of SOL balance, leaving 0 lamports for gas!
  return walletBalanceLamports;
}`,
    fixedCode: `export function computeSweepAmount(walletBalanceLamports, reserveLamports) {
  if (walletBalanceLamports <= reserveLamports) {
    return 0n;
  }
  return walletBalanceLamports - reserveLamports;
}`,
    leanViolation:
      "unsolved goal: balance = 50000000, reserve = 20000000, amount = 50000000 fails `hGuard : balance ≥ reserve + amount` (50000000 < 70000000)",
    leanTheorem: "AgentGuard.MoneyMath.reserve_floor_preserved",
    leanProof: `theorem reserve_floor_preserved (balance reserve amount : Nat)
    (hGuard : balance ≥ reserve + amount) :
    withdrawLamports balance amount ≥ reserve := by
  unfold withdrawLamports
  omega`,
    sampleInput: {
      poolLamports: 50000000,
      weights: [70, 30],
      reserveLamports: 20000000,
      walletBalanceLamports: 50000000,
      feeBps: 100,
      quotedPrice: 1000000,
      poolPrice: 1000000,
      maxSlippageBps: 50,
      nowSec: 1700000100,
      leaseUntilSec: 1700000000,
    },
  },
]);

// Alias for CONTRACTS.md compatibility
export const demoBuggyDiffs = DEMO_BUGGY_DIFFS;

/**
 * Escape a string for safe embedding inside a Lean 4 string literal.
 */
function escapeLeanString(str) {
  return String(str)
    .replace(/\\/g, "\\\\")
    .replace(/"/g, '\\"')
    .replace(/\n/g, "\\n")
    .replace(/\r/g, "\\r")
    .replace(/\t/g, "\\t");
}

/**
 * Evaluate pre-sign Solana transaction policy guardrails matching `AgentGuard.Transaction`.
 * Checks rent-exempt payout floor (>= 890880 lamports), single-tx cap, program allowlist,
 * and locked withdrawal destination.
 */
export function verifyTxPolicy(input = {}) {
  const {
    amountLamports,
    maxTxLamports,
    rentFloorLamports = RENT_EXEMPT_MIN_LAMPORTS,
    programId,
    allowedPrograms,
    dest,
    withdrawTo,
  } = input ?? {};

  const amount = parseNonNegBigInt(amountLamports, "amountLamports");
  const maxTx = parseNonNegBigInt(maxTxLamports, "maxTxLamports");
  const rentFloor = parseNonNegBigInt(rentFloorLamports, "rentFloorLamports");

  const validProgramId = typeof programId === "string" && programId.trim().length > 0;
  const validAllowlist =
    Array.isArray(allowedPrograms) &&
    allowedPrograms.every((p) => typeof p === "string" && p.trim().length > 0);
  const validDest = typeof dest === "string" && dest.trim().length > 0;
  const validWithdrawTo = typeof withdrawTo === "string" && withdrawTo.trim().length > 0;

  const checks = [];

  // 1. payout_meets_rent_floor
  if (!amount.ok || !rentFloor.ok) {
    checks.push({
      id: "payout_meets_rent_floor",
      theorem: "AgentGuard.Transaction.payout_meets_rent_floor",
      passed: false,
      detail: [amount.error, rentFloor.error].filter(Boolean).join("; "),
    });
  } else if (rentFloor.value < RENT_EXEMPT_MIN_LAMPORTS) {
    checks.push({
      id: "payout_meets_rent_floor",
      theorem: "AgentGuard.Transaction.payout_meets_rent_floor",
      passed: false,
      detail: `Rejected: rentFloorLamports=${rentFloor.value} is below Solana's rent-exempt minimum ${RENT_EXEMPT_MIN_LAMPORTS}.`,
    });
  } else if (amount.value < rentFloor.value) {
    checks.push({
      id: "payout_meets_rent_floor",
      theorem: "AgentGuard.Transaction.payout_meets_rent_floor",
      passed: false,
      detail: `Rejected: amountLamports=${amount.value} is below rentFloorLamports=${rentFloor.value} (min ${RENT_EXEMPT_MIN_LAMPORTS}).`,
    });
  } else {
    checks.push({
      id: "payout_meets_rent_floor",
      theorem: "AgentGuard.Transaction.payout_meets_rent_floor",
      passed: true,
      detail: `Safe: amountLamports=${amount.value} >= rentFloorLamports=${rentFloor.value} >= ${RENT_EXEMPT_MIN_LAMPORTS}.`,
    });
  }

  // 2. tx_cap_enforced
  if (!amount.ok || !maxTx.ok) {
    checks.push({
      id: "tx_cap_enforced",
      theorem: "AgentGuard.Transaction.tx_cap_enforced",
      passed: false,
      detail: [amount.error, maxTx.error].filter(Boolean).join("; "),
    });
  } else {
    const passed = amount.value <= maxTx.value;
    checks.push({
      id: "tx_cap_enforced",
      theorem: "AgentGuard.Transaction.tx_cap_enforced",
      passed,
      detail: passed
        ? `Safe: amountLamports=${amount.value} <= maxTxLamports=${maxTx.value}.`
        : `Rejected: amountLamports=${amount.value} exceeds single-tx cap maxTxLamports=${maxTx.value}.`,
    });
  }

  // 3. allowlist_program_permitted
  if (!validProgramId || !validAllowlist) {
    checks.push({
      id: "allowlist_program_permitted",
      theorem: "AgentGuard.Transaction.allowlist_program_permitted",
      passed: false,
      detail: [
        validProgramId ? null : "programId must be a non-empty string",
        validAllowlist ? null : "allowedPrograms must be an array of non-empty strings",
      ]
        .filter(Boolean)
        .join("; "),
    });
  } else {
    const passed = allowedPrograms.includes(programId);
    checks.push({
      id: "allowlist_program_permitted",
      theorem: "AgentGuard.Transaction.allowlist_program_permitted",
      passed,
      detail: passed
        ? `Safe: programId "${programId}" is present in allowlist (${allowedPrograms.length} allowed).`
        : `Rejected: programId "${programId}" is not in allowedPrograms [${allowedPrograms.join(", ")}].`,
    });
  }

  // 4. withdraw_destination_locked
  if (!validDest || !validWithdrawTo) {
    checks.push({
      id: "withdraw_destination_locked",
      theorem: "AgentGuard.Transaction.withdraw_destination_locked",
      passed: false,
      detail: [
        validDest ? null : "dest must be a non-empty string",
        validWithdrawTo ? null : "withdrawTo must be a non-empty string",
      ]
        .filter(Boolean)
        .join("; "),
    });
  } else {
    const passed = dest === withdrawTo;
    checks.push({
      id: "withdraw_destination_locked",
      theorem: "AgentGuard.Transaction.withdraw_destination_locked",
      passed,
      detail: passed
        ? `Safe: dest "${dest}" matches locked withdrawTo address.`
        : `Rejected: dest "${dest}" does not match locked withdrawTo "${withdrawTo}".`,
    });
  }

  const ok = checks.every((c) => c.passed);

  const leanLines = [
    "import AgentGuard",
    "",
    "open AgentGuard.Transaction",
    "",
    `-- Auto-generated by @leansvm/agent-guard (status: ${ok ? "VERIFIED" : "REJECTED"})`,
  ];

  if (ok) {
    const allowlistLean = `[${allowedPrograms.map((p) => `"${escapeLeanString(p)}"`).join(", ")}]`;
    const policyLiteral = `{ maxTxLamports := ${maxTx.value}, rentFloorLamports := ${rentFloor.value}, allowedPrograms := ${allowlistLean}, withdrawTo := "${escapeLeanString(withdrawTo)}" }`;
    const intentLiteral = `{ amountLamports := ${amount.value}, programId := "${escapeLeanString(programId)}", dest := "${escapeLeanString(dest)}" }`;
    leanLines.push(
      `example : txPolicySafe`,
      `    ${policyLiteral}`,
      `    ${intentLiteral} :=`,
      `  (tx_policy_all_safe _ _).mp (by decide)`
    );
  } else {
    for (const c of checks) {
      if (!c.passed) {
        leanLines.push(`-- VIOLATION (${c.theorem}): ${c.detail}`);
      }
    }
  }

  return {
    ok,
    checks,
    leanSnippet: leanLines.join("\n") + "\n",
    metrics: {
      amountLamports: amount.ok ? amount.value.toString() : null,
      maxTxLamports: maxTx.ok ? maxTx.value.toString() : null,
      rentFloorLamports: rentFloor.ok ? rentFloor.value.toString() : null,
      rentExemptMinLamports: RENT_EXEMPT_MIN_LAMPORTS.toString(),
      programId: validProgramId ? programId : null,
      allowedProgramsCount: validAllowlist ? allowedPrograms.length : 0,
      dest: validDest ? dest : null,
      withdrawTo: validWithdrawTo ? withdrawTo : null,
    },
  };
}

/**
 * Strip Lean `--` line comments and nested `/- ... -/` block comments while preserving line numbers.
 */
function stripLeanCommentsPreserveLines(source) {
  let out = "";
  let i = 0;
  let blockDepth = 0;
  let inString = false;

  while (i < source.length) {
    const ch = source[i];
    const next = source[i + 1];

    if (blockDepth > 0) {
      if (ch === "/" && next === "-") {
        blockDepth++;
        out += "  ";
        i += 2;
      } else if (ch === "-" && next === "/") {
        blockDepth--;
        out += "  ";
        i += 2;
      } else {
        out += ch === "\n" ? "\n" : " ";
        i++;
      }
      continue;
    }

    if (inString) {
      if (ch === "\\" && i + 1 < source.length) {
        out += source[i + 1] === "\n" ? "\n" : "  ";
        i += 2;
        continue;
      }
      if (ch === '"') {
        inString = false;
        out += '"';
      } else {
        out += ch === "\n" ? "\n" : " ";
      }
      i++;
      continue;
    }

    if (ch === '"') {
      inString = true;
      out += '"';
      i++;
      continue;
    }

    if (ch === "/" && next === "-") {
      blockDepth = 1;
      out += "  ";
      i += 2;
      continue;
    }

    if (ch === "-" && next === "-") {
      while (i < source.length && source[i] !== "\n") {
        out += " ";
        i++;
      }
      continue;
    }

    out += ch;
    i++;
  }

  return out;
}

const REGEX_PREV_KEYWORDS = new Set([
  "return",
  "case",
  "throw",
  "typeof",
  "void",
  "delete",
  "in",
  "of",
  "instanceof",
  "await",
  "yield",
  "new",
  "else",
  "do",
]);

/**
 * Strip JS/TS comments, string/template literal text, and regex literal bodies while preserving
 * exact 1-based line numbers and template `${...}` expressions.
 */
function stripJsCommentsAndStringsPreserveLines(source) {
  let out = "";
  let i = 0;
  let lastToken = "";
  const templateBraceStack = [];

  function canStartRegex() {
    if (!lastToken) return true;
    if (REGEX_PREV_KEYWORDS.has(lastToken)) return true;
    const ch = lastToken[lastToken.length - 1];
    return "([{:;,=!&|?+-*%^~<>".includes(ch);
  }

  while (i < source.length) {
    const ch = source[i];
    const next = source[i + 1];

    // Line comment
    if (ch === "/" && next === "/") {
      while (i < source.length && source[i] !== "\n") {
        out += " ";
        i++;
      }
      continue;
    }

    // Block comment
    if (ch === "/" && next === "*") {
      out += "  ";
      i += 2;
      while (i < source.length) {
        if (source[i] === "*" && source[i + 1] === "/") {
          out += "  ";
          i += 2;
          break;
        }
        out += source[i] === "\n" ? "\n" : " ";
        i++;
      }
      continue;
    }

    // Regex literal
    if (ch === "/" && canStartRegex()) {
      out += "/";
      i++;
      let inClass = false;
      while (i < source.length) {
        const rc = source[i];
        if (rc === "\\" && i + 1 < source.length) {
          out += source[i + 1] === "\n" ? "\n" : "  ";
          i += 2;
          continue;
        }
        if (rc === "[") {
          inClass = true;
          out += " ";
          i++;
          continue;
        }
        if (rc === "]") {
          inClass = false;
          out += " ";
          i++;
          continue;
        }
        if (rc === "/" && !inClass) {
          out += "/";
          i++;
          while (i < source.length && /[a-z]/i.test(source[i])) {
            out += source[i];
            i++;
          }
          break;
        }
        if (rc === "\n") {
          out += "\n";
          i++;
          break;
        }
        out += " ";
        i++;
      }
      lastToken = ")";
      continue;
    }

    // Single or double quoted string
    if (ch === "'" || ch === '"') {
      const quote = ch;
      out += quote;
      i++;
      while (i < source.length) {
        const sc = source[i];
        if (sc === "\\" && i + 1 < source.length) {
          out += source[i + 1] === "\n" ? "\n" : "  ";
          i += 2;
          continue;
        }
        if (sc === quote) {
          out += quote;
          i++;
          break;
        }
        out += sc === "\n" ? "\n" : " ";
        i++;
      }
      lastToken = quote;
      continue;
    }

    // Template literal start or resume after `}`
    if (ch === "`") {
      out += "`";
      i++;
      while (i < source.length) {
        const tc = source[i];
        if (tc === "\\" && i + 1 < source.length) {
          out += source[i + 1] === "\n" ? "\n" : "  ";
          i += 2;
          continue;
        }
        if (tc === "`") {
          out += "`";
          i++;
          lastToken = "`";
          break;
        }
        if (tc === "$" && source[i + 1] === "{") {
          out += "${";
          i += 2;
          templateBraceStack.push(0);
          lastToken = "{";
          break;
        }
        out += tc === "\n" ? "\n" : " ";
        i++;
      }
      continue;
    }

    // Track braces inside template `${...}` expressions
    if (templateBraceStack.length > 0) {
      if (ch === "{") {
        templateBraceStack[templateBraceStack.length - 1]++;
      } else if (ch === "}") {
        if (templateBraceStack[templateBraceStack.length - 1] === 0) {
          templateBraceStack.pop();
          out += "}";
          i++;
          // Resume template literal body
          while (i < source.length) {
            const tc = source[i];
            if (tc === "\\" && i + 1 < source.length) {
              out += source[i + 1] === "\n" ? "\n" : "  ";
              i += 2;
              continue;
            }
            if (tc === "`") {
              out += "`";
              i++;
              lastToken = "`";
              break;
            }
            if (tc === "$" && source[i + 1] === "{") {
              out += "${";
              i += 2;
              templateBraceStack.push(0);
              lastToken = "{";
              break;
            }
            out += tc === "\n" ? "\n" : " ";
            i++;
          }
          continue;
        } else {
          templateBraceStack[templateBraceStack.length - 1]--;
        }
      }
    }

    // Track last non-whitespace token for regex disambiguation
    if (/[A-Za-z_$]/.test(ch)) {
      let end = i + 1;
      while (end < source.length && /[A-Za-z0-9_$]/.test(source[end])) end++;
      const ident = source.slice(i, end);
      out += ident;
      lastToken = ident;
      i = end;
      continue;
    }

    if (!/\s/.test(ch)) {
      lastToken = ch;
    }
    out += ch;
    i++;
  }

  return out;
}

const MONEY_IDENTIFIER_RE =
  /\b[A-Za-z0-9_]*(?:lamport|payout|pool|share|fee|reserve|carryLamport|balance|treasury|vault|reward|sweep|withdraw|amount|u64|sol|bps)[A-Za-z0-9_]*\b/i;

/**
 * Deterministic static scanner for JS/TS and Lean 4 Solana money-math bugs.
 * Detects:
 *  (a) floating-point arithmetic on lamports (`Math.round`/`Math.floor`/`Math.ceil`, float multipliers, non-BigInt division)
 *  (b) unchecked `bps` calculations without a `<= 10000` guard
 *  (c) `Number(...)` / `parseInt(...)` / `parseFloat(...)` casts on raw u64/lamport values (> 2^53 precision loss)
 *  (d) missing reserve floor check before withdraw/sweep/transfer
 *  (e) `sorry` or custom `axiom` in `.lean` files
 */
export function scanSourceForMoneyBugs(sourceCode, filename = "") {
  const raw = String(sourceCode ?? "");
  const fileLabel = String(filename ?? "");
  const lowerFile = fileLabel.toLowerCase();
  const rawLines = raw.split(/\r?\n/);
  const findings = [];

  const isExplicitLean = lowerFile.endsWith(".lean");
  const isExplicitJsTs = /\.(?:m?js|cjs|tsx?|jsx)$/.test(lowerFile);
  const looksLikeLean =
    !isExplicitJsTs &&
    (/^\s*(?:import\s+[A-Z]|namespace\s+|theorem\s+|lemma\s+|(?:private\s+|protected\s+)?axiom\s+|structure\s+|inductive\s+)/m.test(
      raw
    ) ||
      /:=\s*by\b/.test(raw));

  // (e) Lean 4 proof-integrity checks
  if (isExplicitLean || looksLikeLean) {
    const leanClean = stripLeanCommentsPreserveLines(raw);
    const leanLines = leanClean.split(/\r?\n/);

    for (let idx = 0; idx < leanLines.length; idx++) {
      const line = leanLines[idx];
      // sorry and its equivalents: admit, native_decide (trusts the compiler), skipping the kernel check.
      if (/\b(sorry|admit|native_decide|debug\.skipKernelTC)\b/.test(line)) {
        findings.push({
          id: "forbidden-sorry",
          line: idx + 1,
          severity: "critical",
          rule: "no-sorry",
          theorem: "Lean4.Kernel.NoSorry",
          snippet: (rawLines[idx] ?? "").trim(),
          fix: "Replace `sorry` with a complete Lean 4 proof term or tactic proof.",
        });
      }
      if (/^\s*(?:private\s+|protected\s+)?axiom\b/.test(line)) {
        findings.push({
          id: "forbidden-axiom",
          line: idx + 1,
          severity: "critical",
          rule: "no-custom-axiom",
          theorem: "Lean4.Kernel.NoCustomAxiom",
          snippet: (rawLines[idx] ?? "").trim(),
          fix: "Remove the custom `axiom` declaration and prove the property as a `theorem`.",
        });
      }
    }

    if (isExplicitLean) {
      return {
        ok: findings.length === 0,
        filename: fileLabel || null,
        findings,
      };
    }
  }

  // JS/TS static checks (skip if inline snippet is pure Lean with no JS syntax)
  if (!isExplicitLean && !(looksLikeLean && !isExplicitJsTs && !/\b(?:function|const|let|var|export|return|Math\.|Number\(|BigInt\()\b/.test(raw))) {
    const clean = stripJsCommentsAndStringsPreserveLines(raw);
    const cleanLines = clean.split(/\r?\n/);
    const fileHasMoneyTerms = MONEY_IDENTIFIER_RE.test(clean);

    const hasBpsGuard =
      /(?:<=\s*10_?000n?|<\s*10_?001n?|>\s*10_?000n?|>=\s*10_?001n?|10_?000n?\s*>=|10_?000n?\s*<|\bMAX_BPS\b)/.test(
        clean
      );
    const hasReserveGuard =
      /\b[A-Za-z0-9_]*(?:reserve|rentFloor|rentExempt|gasFloor|minBalance|keepLamports)[A-Za-z0-9_]*\b/i.test(
        clean
      );
    const fileHasBalance =
      /\b[A-Za-z0-9_]*(?:balance|lamports)[A-Za-z0-9_]*\b/i.test(clean);

    for (let idx = 0; idx < cleanLines.length; idx++) {
      const line = cleanLines[idx];
      const rawSnippet = (rawLines[idx] ?? "").trim();
      const lineHasMoney = MONEY_IDENTIFIER_RE.test(line);

      // (a) Floating-point arithmetic on lamports
      const hasMathFloatRound =
        /\bMath\.(?:round|floor|ceil|trunc)\s*\(/.test(line) &&
        lineHasMoney;
      const hasFloatLiteralMoneyArith =
        lineHasMoney &&
        /[*/]/.test(line) &&
        /(?:\b\d+\.\d+\b|\b\d+e[+-]?\d+\b)/i.test(line);
      const hasNonBigIntLiteralDiv =
        lineHasMoney &&
        /(?:\)|[A-Za-z_][A-Za-z0-9_]*)\s*\/\s*\d+(?![n\d._])\b/.test(line);
      const hasPreDivideRatio =
        lineHasMoney &&
        /\*\s*\(\s*[A-Za-z_][A-Za-z0-9_]*\s*\/\s*[A-Za-z_][A-Za-z0-9_]*\s*\)/.test(line);

      if (
        hasMathFloatRound ||
        hasFloatLiteralMoneyArith ||
        hasNonBigIntLiteralDiv ||
        hasPreDivideRatio
      ) {
        findings.push({
          id: "float-lamport-arithmetic",
          line: idx + 1,
          severity: "high",
          rule: "no-float-lamports",
          theorem: "AgentGuard.MoneyMath.lamport_split_conserved",
          snippet: rawSnippet,
          fix: "Use exact BigInt integer arithmetic with floor division `(pool * weight) / totalWeight` and retain `carry = pool - sum(payouts)`.",
        });
      }

      // (b) Unchecked bps without <= 10000 guard
      const hasBpsCalc =
        /\b(?:[A-Za-z0-9_]*bps|creatorFee|feeBps|slippageBps)\b/i.test(line) &&
        (/[*/]/.test(line) || /\b10_?000n?\b/.test(line));
      if (!hasBpsGuard && hasBpsCalc) {
        findings.push({
          id: "unchecked-bps-bound",
          line: idx + 1,
          severity: "high",
          rule: "require-bps-bound",
          theorem: "AgentGuard.MoneyMath.bps_fee_bounded",
          snippet: rawSnippet,
          fix: "Enforce `if (bps < 0n || bps > 10000n) throw new RangeError(...)` before computing basis-point fees.",
        });
      }

      // (c) Number(...) / parseInt(...) / parseFloat(...) cast on raw u64/lamport values
      if (
        /\b(?:Number|parseInt|parseFloat)\s*\(\s*[^)\n]*(?:lamport|u64|amount|balance|supply|pool|payout|vault|reserve|treasury|carry|rawSol|tokenAmount|rawAmount|feeLamports)[^)\n]*\)/i.test(
          line
        )
      ) {
        findings.push({
          id: "unsafe-number-cast-lamports",
          line: idx + 1,
          severity: "high",
          rule: "no-number-cast-u64",
          theorem: "AgentGuard.MoneyMath.lamport_split_conserved",
          snippet: rawSnippet,
          fix: "Parse u64/lamport strings with `BigInt(...)` instead of `Number()`/`parseInt()`/`parseFloat()` to avoid precision loss above 2^53 - 1.",
        });
      }

      // (d) Missing reserve floor check before withdraw/sweep/transfer
      if (!hasReserveGuard && fileHasBalance) {
        const hasWithdrawAction =
          /(?:\bfunction\s+[A-Za-z0-9_]*(?:sweep|withdraw|transfer|drain)[A-Za-z0-9_]*|\b(?:SystemProgram\.transfer|transferLamports|withdrawLamports|sweepBalance|sweepTreasury|sendLamports|withdraw|sweep)\s*\(|(?:const|let|var)\s+[A-Za-z0-9_]*(?:sweep|withdraw|transfer)[A-Za-z0-9_]*\s*=)/i.test(
            line
          );
        if (hasWithdrawAction) {
          findings.push({
            id: "missing-reserve-floor-check",
            line: idx + 1,
            severity: "high",
            rule: "require-reserve-floor",
            theorem: "AgentGuard.MoneyMath.reserve_floor_preserved",
            snippet: rawSnippet,
            fix: "Guard withdrawals with `if (walletBalance < reserveLamports + amount) throw ...` to preserve the SOL gas reserve floor.",
          });
        }
      }
    }
  }

  return {
    ok: findings.length === 0,
    filename: fileLabel || null,
    findings,
  };
}

/**
 * Inspect either a known demo diff ID or an arbitrary code/diff snippet for Solana money-math hazards.
 */
export function inspectAiDiff({ diffId, code, filename } = {}) {
  if (diffId) {
    const match = DEMO_BUGGY_DIFFS.find((d) => d.id === diffId);
    if (!match) {
      return {
        ok: false,
        error: `Unknown diffId "${diffId}". Valid ids: ${DEMO_BUGGY_DIFFS.map((d) => d.id).join(", ")}`,
        findings: [],
      };
    }
    const evaluation = checkMoneyInvariants(match.sampleInput);
    return {
      ok: true,
      mode: "demo",
      diff: match,
      evaluation,
      findings: [
        {
          id: match.id,
          severity: "high",
          theorem: match.leanTheorem,
          message: match.summary,
          leanViolation: match.leanViolation,
        },
      ],
    };
  }

  const rawText = String(code ?? "");
  const scanned = scanSourceForMoneyBugs(rawText, filename ?? "");
  const findings = scanned.findings.map((f) => ({
    ...f,
    message: f.fix,
  }));

  return {
    ok: scanned.ok,
    mode: "static-scan",
    findings,
    checkedChars: rawText.length,
  };
}

/**
 * Generate a portable Git pre-commit hook script that runs `leansvm-guard check`.
 */
export function generatePreCommitHook({ command = "npx leansvm-guard check" } = {}) {
  return [
    "#!/usr/bin/env sh",
    "set -e",
    "",
    "# @leansvm/agent-guard pre-commit verification",
    "# Blocks commits containing Lean `sorry`, custom `axiom`, or failing `lake build`.",
    command,
    "",
  ].join("\n");
}

/**
 * Generate MCP server configuration for Claude Code, Codex, and Cursor.
 */
export function generateMcpConfig({
  serverName = "leansvm-agent-guard",
  command = "npx",
  args = ["-y", "@leansvm/agent-guard", "mcp"],
} = {}) {
  return {
    mcpServers: {
      [serverName]: {
        command,
        args,
      },
    },
  };
}
