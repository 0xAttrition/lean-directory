/**
 * Input bounds for the transaction firewall. One validator for the library, the stdio MCP tool and
 * any HTTP route, so the limits are identical everywhere. Runs before any decoding or BigInt work.
 */
import {
  isPubkey,
  SYSTEM_PROGRAM_ID,
  COMPUTE_BUDGET_PROGRAM_ID,
  TOKEN_PROGRAM_ID,
  TOKEN_2022_PROGRAM_ID,
  STAKE_PROGRAM_ID,
  BPF_LOADER_UPGRADEABLE_ID,
} from "./tx-decoder.mjs";

export const FIREWALL_LIMITS = Object.freeze({
  maxBodyBytes: 64 * 1024, // for HTTP callers: cap the streamed body before JSON.parse
  maxTxBytes: 2048,
  maxBase64Chars: 2800,
  maxBase58Chars: 2800,
  maxHexChars: 4096,
  maxLookupTables: 16,
  maxLookupTableAddresses: 256,
  maxAllowedPrograms: 64,
  maxTrackedAccounts: 16,
  maxDebitBounds: 64,
  maxTokenOutflowCaps: 16,
});

const U64_MAX = 18446744073709551615n;

// Every opt-out is deliberate. Mirrors `AgentGuard.Firewall.defaultPolicy` (checked by a test).
export const FIREWALL_DEFAULT_POLICY = Object.freeze({
  maxTotalOutflowLamports: "0",
  minRentFloorLamports: "890880",
  allowedPrograms: Object.freeze([
    SYSTEM_PROGRAM_ID, COMPUTE_BUDGET_PROGRAM_ID, TOKEN_PROGRAM_ID,
    TOKEN_2022_PROGRAM_ID, STAKE_PROGRAM_ID, BPF_LOADER_UPGRADEABLE_ID,
  ]),
  enforceAllowlist: true,
  blockAuthorityChanges: true,
  blockAuthorityInit: true,
  blockProgramUpgrades: true,
  blockCloseAccount: true,
  blockTokenApprovals: true,
  blockTokenBurns: true,
  blockUnresolvedAlt: true,
  // JS-only (not in Lean's defaultPolicy): fee cap, and per-mint caps in token base units. No mint
  // is listed, so every token outflow from a protected account blocks by default.
  maxFeeLamports: "10000000",
  tokenOutflowCaps: Object.freeze({}),
});

const BOOL_KEYS = [
  "enforceAllowlist", "blockAuthorityChanges", "blockAuthorityInit", "blockProgramUpgrades", "blockCloseAccount",
  "blockTokenApprovals", "blockTokenBurns", "blockUnresolvedAlt",
];
// Accepted for API compatibility; these rules are unconditional and cannot be turned off.
const ALWAYS_ON_KEYS = ["blockNonceWithAdmin", "blockUnknownDiscriminants"];
const TOP_KEYS = new Set([
  "transaction", "encoding", "signer", "signerBalanceLamports", "trackedAccounts",
  "addressLookupTables", "policy", "resolveAltsViaRpc", "debitBounds",
]);

function parseU64(raw, label, errors) {
  if (typeof raw === "number" && Number.isSafeInteger(raw) && raw >= 0) return BigInt(raw);
  if (typeof raw === "string" && /^\d{1,20}$/.test(raw) && BigInt(raw) <= U64_MAX) return BigInt(raw);
  errors.push(`${label} must be a decimal string or safe integer in 0..2^64-1`);
  return null;
}

function pubkeyList(raw, label, max, errors) {
  if (!Array.isArray(raw)) {
    errors.push(`${label} must be an array`);
    return [];
  }
  if (raw.length > max) {
    errors.push(`${label} has ${raw.length} entries; limit is ${max}`);
    return [];
  }
  raw.forEach((k, i) => {
    if (!isPubkey(k)) errors.push(`${label}[${i}] is not a 32-byte Base58 address`);
  });
  return raw;
}

const isPlainObject = (v) => v !== null && typeof v === "object" && !Array.isArray(v);

/**
 * Validate and normalize a firewall request. Unknown keys are rejected so a misspelled policy flag
 * can never silently weaken the policy.
 * Returns `{ ok: true, value }` or `{ ok: false, errors }`.
 */
export function validateFirewallInput(input) {
  const errors = [];
  if (!isPlainObject(input)) return { ok: false, errors: ["request must be a JSON object"] };
  for (const k of Object.keys(input)) if (!TOP_KEYS.has(k)) errors.push(`unknown field "${k}"`);
  if (input.resolveAltsViaRpc !== undefined && input.resolveAltsViaRpc !== false) {
    errors.push("resolveAltsViaRpc is not supported here; pass addressLookupTables instead");
  }

  const encoding = input.encoding ?? "base64";
  if (!["base64", "base58", "hex"].includes(encoding)) errors.push('encoding must be "base64", "base58" or "hex"');
  const cap = { base64: FIREWALL_LIMITS.maxBase64Chars, base58: FIREWALL_LIMITS.maxBase58Chars, hex: FIREWALL_LIMITS.maxHexChars }[encoding];
  if (typeof input.transaction !== "string" || input.transaction.length === 0) {
    errors.push("transaction must be a non-empty string");
  } else if (cap && input.transaction.length > cap) {
    errors.push(`transaction has ${input.transaction.length} ${encoding} characters; limit is ${cap}`);
  }

  if (input.signer !== undefined && !isPubkey(input.signer)) errors.push("signer is not a 32-byte Base58 address");
  const signerBalance =
    input.signerBalanceLamports === undefined ? null : parseU64(input.signerBalanceLamports, "signerBalanceLamports", errors);
  const trackedAccounts =
    input.trackedAccounts === undefined ? [] : pubkeyList(input.trackedAccounts, "trackedAccounts", FIREWALL_LIMITS.maxTrackedAccounts, errors);

  // Caller-supplied upper bounds for debits whose amount depends on on-chain state
  // (closes, sweeps, merges, payer rent): { "<instruction index>": "<lamports>" }.
  const debitBounds = new Map();
  if (input.debitBounds !== undefined) {
    if (!isPlainObject(input.debitBounds)) errors.push("debitBounds must be an object of instruction index -> lamports");
    else {
      const entries = Object.entries(input.debitBounds);
      if (entries.length > FIREWALL_LIMITS.maxDebitBounds) {
        errors.push(`debitBounds has ${entries.length} entries; limit is ${FIREWALL_LIMITS.maxDebitBounds}`);
      } else {
        for (const [k, v] of entries) {
          if (!/^\d{1,3}$/.test(k)) errors.push(`debitBounds key "${String(k).slice(0, 20)}" must be an instruction index`);
          else debitBounds.set(Number(k), parseU64(v, `debitBounds[${k}]`, errors));
        }
      }
    }
  }

  const addressLookupTables = Object.create(null);
  if (input.addressLookupTables !== undefined) {
    if (!isPlainObject(input.addressLookupTables)) {
      errors.push("addressLookupTables must be an object of table address -> address array");
    } else {
      const entries = Object.entries(input.addressLookupTables);
      if (entries.length > FIREWALL_LIMITS.maxLookupTables) {
        errors.push(`addressLookupTables has ${entries.length} tables; limit is ${FIREWALL_LIMITS.maxLookupTables}`);
      } else {
        for (const [table, addrs] of entries) {
          if (!isPubkey(table)) errors.push(`lookup table key "${String(table).slice(0, 60)}" is not a 32-byte Base58 address`);
          addressLookupTables[table] = pubkeyList(addrs, `addressLookupTables[${String(table).slice(0, 60)}]`, FIREWALL_LIMITS.maxLookupTableAddresses, errors);
        }
      }
    }
  }

  const rawPolicy = input.policy ?? {};
  const policy = { ...FIREWALL_DEFAULT_POLICY };
  if (!isPlainObject(rawPolicy)) {
    errors.push("policy must be an object");
  } else {
    for (const [k, v] of Object.entries(rawPolicy)) {
      if (k === "maxTotalOutflowLamports" || k === "minRentFloorLamports" || k === "maxFeeLamports" || k === "tokenOutflowCaps") policy[k] = v;
      else if (k === "allowedPrograms") policy[k] = pubkeyList(v, "policy.allowedPrograms", FIREWALL_LIMITS.maxAllowedPrograms, errors);
      else if (BOOL_KEYS.includes(k)) {
        if (typeof v !== "boolean") errors.push(`policy.${k} must be a boolean`);
        policy[k] = v;
      } else if (ALWAYS_ON_KEYS.includes(k)) {
        if (v !== true) errors.push(`policy.${k} is always on and cannot be disabled`);
      } else errors.push(`unknown policy field "${k}"`);
    }
  }
  const maxOutflow = parseU64(policy.maxTotalOutflowLamports, "policy.maxTotalOutflowLamports", errors);
  const minRentFloor = parseU64(policy.minRentFloorLamports, "policy.minRentFloorLamports", errors);
  const maxFee = parseU64(policy.maxFeeLamports, "policy.maxFeeLamports", errors);
  const tokenCaps = new Map();
  const capEntries = isPlainObject(policy.tokenOutflowCaps) ? Object.entries(policy.tokenOutflowCaps) : null;
  if (!capEntries) errors.push("policy.tokenOutflowCaps must be an object of mint -> token base units");
  else if (capEntries.length > FIREWALL_LIMITS.maxTokenOutflowCaps) {
    errors.push(`policy.tokenOutflowCaps has ${capEntries.length} mints; limit is ${FIREWALL_LIMITS.maxTokenOutflowCaps}`);
  } else {
    for (const [mint, cap] of capEntries) {
      if (!isPubkey(mint)) errors.push(`policy.tokenOutflowCaps key "${String(mint).slice(0, 60)}" is not a 32-byte Base58 address`);
      else tokenCaps.set(mint, parseU64(cap, `policy.tokenOutflowCaps[${mint}]`, errors));
    }
  }

  if (errors.length > 0) return { ok: false, errors };
  return {
    ok: true,
    value: {
      transaction: input.transaction,
      encoding,
      signer: input.signer ?? null,
      signerBalance,
      trackedAccounts,
      addressLookupTables,
      debitBounds,
      policy: { ...policy, maxOutflow, minRentFloor, maxFee, tokenCaps, allowedPrograms: [...policy.allowedPrograms] },
    },
  };
}
