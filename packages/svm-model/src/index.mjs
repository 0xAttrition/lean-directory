/**
 * @leansvm/svm-model
 *
 * JavaScript runtime mirror of the Lean 4 SVM formal model in `SvmModel/`.
 * Pure ESM with zero external dependencies.
 */

/** Solana mainnet fixed account storage overhead in bytes (Agave `ACCOUNT_STORAGE_OVERHEAD`). */
export const SOLANA_ACCOUNT_OVERHEAD_BYTES = 128n;

/** Solana mainnet rent rate in lamports per byte-year (`DEFAULT_LAMPORTS_PER_BYTE_YEAR`). */
export const LAMPORTS_PER_BYTE_YEAR = 3480n;

/** Solana mainnet rent-exemption threshold in years (`DEFAULT_EXEMPTION_THRESHOLD`). */
export const EXEMPTION_THRESHOLD_YEARS = 2n;

/** Exact Lean 4 toolchain pinned in `lean-toolchain`. */
export const LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0";

function toNonNegBigInt(value, label) {
  if (typeof value === "bigint") {
    if (value < 0n) {
      throw new RangeError(`${label} must be non-negative`);
    }
    return value;
  }
  if (typeof value === "number" && Number.isSafeInteger(value)) {
    if (value < 0) {
      throw new RangeError(`${label} must be non-negative`);
    }
    return BigInt(value);
  }
  throw new TypeError(`${label} must be a non-negative safe integer or bigint`);
}

/**
 * Exact Solana mainnet rent-exempt minimum balance in lamports for an account
 * holding `dataLen` bytes of data.
 *
 * Formula: `(128 + dataLen) * 3480 * 2` = `(128 + dataLen) * 6960`.
 *
 * @param {number | bigint} dataLen
 * @returns {bigint}
 */
export function rentExemptMinimum(dataLen) {
  const bytes = toNonNegBigInt(dataLen, "dataLen");
  return (
    (SOLANA_ACCOUNT_OVERHEAD_BYTES + bytes) *
    LAMPORTS_PER_BYTE_YEAR *
    EXEMPTION_THRESHOLD_YEARS
  );
}

/**
 * Simulate an SVM debit/credit lamport transfer between two accounts.
 * Mirrors `SvmModel.Execution.debitCreditTransfer`.
 *
 * @param {object} from
 * @param {object} to
 * @param {string | number | bigint} callerProgram
 * @param {number | bigint} amount
 * @returns {object}
 */
export function simulateTransfer(from, to, callerProgram, amount) {
  if (!from || typeof from !== "object" || !to || typeof to !== "object") {
    return {
      ok: false,
      code: "INVALID_ACCOUNT",
      reason: "from and to accounts must be objects",
    };
  }

  let amt;
  let fromLamports;
  let toLamports;
  try {
    amt = toNonNegBigInt(amount, "amount");
    fromLamports = toNonNegBigInt(from.lamports, "from.lamports");
    toLamports = toNonNegBigInt(to.lamports, "to.lamports");
  } catch (err) {
    return {
      ok: false,
      code: "INVALID_AMOUNT",
      reason: err.message,
    };
  }

  if (from.owner !== callerProgram) {
    return {
      ok: false,
      code: "OWNER_MISMATCH",
      theorem: "SvmModel.Execution.transfer_requires_owner",
      reason: "only the owning program may debit an account's lamports",
    };
  }

  if (!from.isSigner) {
    return {
      ok: false,
      code: "MISSING_SIGNER",
      theorem: "SvmModel.Execution.transfer_requires_signer",
      reason: "source account must be a transaction signer",
    };
  }

  if (!from.isWritable) {
    return {
      ok: false,
      code: "SOURCE_READONLY",
      theorem: "SvmModel.Execution.transfer_requires_writable",
      reason: "source account must be writable",
    };
  }

  if (from.executable) {
    return {
      ok: false,
      code: "SOURCE_EXECUTABLE",
      theorem: "SvmModel.Execution.transfer_rejects_executable",
      reason: "executable source account cannot be debited",
    };
  }

  if (!to.isWritable) {
    return {
      ok: false,
      code: "DEST_READONLY",
      theorem: "SvmModel.Execution.transfer_requires_writable",
      reason: "destination account must be writable",
    };
  }

  if (to.executable) {
    return {
      ok: false,
      code: "DEST_EXECUTABLE",
      theorem: "SvmModel.Execution.transfer_rejects_executable",
      reason: "executable destination account cannot be modified",
    };
  }

  if (amt > fromLamports) {
    return {
      ok: false,
      code: "INSUFFICIENT_FUNDS",
      theorem: "SvmModel.Execution.transfer_rejects_overdraft",
      reason: "transfer amount exceeds source lamport balance",
    };
  }

  const nextFrom = { ...from, lamports: fromLamports - amt };
  const nextTo = { ...to, lamports: toLamports + amt };
  const totalLamportsBefore = fromLamports + toLamports;
  const totalLamportsAfter = nextFrom.lamports + nextTo.lamports;

  return {
    ok: true,
    from: nextFrom,
    to: nextTo,
    amount: amt,
    totalLamportsBefore,
    totalLamportsAfter,
  };
}

/**
 * Simulate an SVM account data mutation.
 * Mirrors `SvmModel.Execution.mutateAccountData`.
 *
 * @param {object} account
 * @param {string | number | bigint} callerProgram
 * @param {number | bigint} newDataLen
 * @param {string | number | bigint} newDataHash
 * @returns {object}
 */
export function simulateMutateData(account, callerProgram, newDataLen, newDataHash) {
  if (!account || typeof account !== "object") {
    return {
      ok: false,
      code: "INVALID_ACCOUNT",
      reason: "account must be an object",
    };
  }

  if (account.owner !== callerProgram) {
    return {
      ok: false,
      code: "OWNER_MISMATCH",
      theorem: "SvmModel.Execution.non_owner_cannot_mutate_data",
      reason: "only the owning program may mutate account data",
    };
  }

  if (!account.isWritable) {
    return {
      ok: false,
      code: "ACCOUNT_READONLY",
      theorem: "SvmModel.Execution.readonly_account_immutable",
      reason: "read-only account data cannot be mutated",
    };
  }

  if (account.executable) {
    return {
      ok: false,
      code: "ACCOUNT_EXECUTABLE",
      theorem: "SvmModel.Execution.executable_account_immutable",
      reason: "executable account data cannot be mutated",
    };
  }

  let dataLen;
  try {
    dataLen = toNonNegBigInt(newDataLen, "newDataLen");
  } catch (err) {
    return {
      ok: false,
      code: "INVALID_DATA_LEN",
      reason: err.message,
    };
  }

  return {
    ok: true,
    account: {
      ...account,
      dataLen,
      dataHash: newDataHash,
    },
  };
}

/**
 * Check CPI privilege propagation from caller to callee.
 * Mirrors `SvmModel.Execution.cpiInvoke`.
 *
 * @param {{ pubkey: string | number | bigint, isSigner: boolean, isWritable: boolean }} callerMeta
 * @param {{ pubkey: string | number | bigint, isSigner: boolean, isWritable: boolean }} calleeMeta
 * @returns {object}
 */
export function checkCpiPrivilege(callerMeta, calleeMeta) {
  if (!callerMeta || typeof callerMeta !== "object" || !calleeMeta || typeof calleeMeta !== "object") {
    return {
      ok: false,
      code: "INVALID_META",
      reason: "callerMeta and calleeMeta must be objects",
    };
  }

  if (callerMeta.pubkey !== calleeMeta.pubkey) {
    return {
      ok: false,
      code: "PUBKEY_MISMATCH",
      reason: "CPI callee account pubkey must match caller account pubkey",
    };
  }

  const callerSigner = Boolean(callerMeta.isSigner);
  const callerWritable = Boolean(callerMeta.isWritable);
  const calleeSigner = Boolean(calleeMeta.isSigner);
  const calleeWritable = Boolean(calleeMeta.isWritable);

  if (calleeSigner && !callerSigner) {
    return {
      ok: false,
      code: "SIGNER_ESCALATION",
      theorem: "SvmModel.Execution.cpi_no_signer_escalation",
      reason: "CPI cannot escalate isSigner privilege beyond the caller",
    };
  }

  if (calleeWritable && !callerWritable) {
    return {
      ok: false,
      code: "WRITABLE_ESCALATION",
      theorem: "SvmModel.Execution.cpi_no_writable_escalation",
      reason: "CPI cannot escalate isWritable privilege beyond the caller",
    };
  }

  return {
    ok: true,
    granted: {
      pubkey: calleeMeta.pubkey,
      isSigner: calleeSigner,
      isWritable: calleeWritable,
    },
  };
}

/**
 * Index of all public Lean 4 theorems proven in `SvmModel/Account.lean`
 * and `SvmModel/Execution.lean`.
 */
export const SVM_THEOREMS = Object.freeze([
  Object.freeze({
    name: "rent_exempt_zero_bytes_exact",
    fqn: "SvmModel.Account.rent_exempt_zero_bytes_exact",
    module: "SvmModel.Account",
    file: "SvmModel/Account.lean",
    rule: "Rent exemption",
    summary: "rentExemptMinimum 0 = 890880",
  }),
  Object.freeze({
    name: "rent_exempt_spl_mint_exact",
    fqn: "SvmModel.Account.rent_exempt_spl_mint_exact",
    module: "SvmModel.Account",
    file: "SvmModel/Account.lean",
    rule: "Rent exemption",
    summary: "rentExemptMinimum 82 = 1461600 (82-byte SPL Mint)",
  }),
  Object.freeze({
    name: "rent_exempt_spl_token_account_exact",
    fqn: "SvmModel.Account.rent_exempt_spl_token_account_exact",
    module: "SvmModel.Account",
    file: "SvmModel/Account.lean",
    rule: "Rent exemption",
    summary: "rentExemptMinimum 165 = 2039280 (165-byte SPL Token Account)",
  }),
  Object.freeze({
    name: "rent_exempt_monotonic",
    fqn: "SvmModel.Account.rent_exempt_monotonic",
    module: "SvmModel.Account",
    file: "SvmModel/Account.lean",
    rule: "Rent exemption",
    summary: "a <= b implies rentExemptMinimum a <= rentExemptMinimum b",
  }),
  Object.freeze({
    name: "rent_exempt_positive",
    fqn: "SvmModel.Account.rent_exempt_positive",
    module: "SvmModel.Account",
    file: "SvmModel/Account.lean",
    rule: "Rent exemption",
    summary: "0 < rentExemptMinimum dataLen for every dataLen",
  }),
  Object.freeze({
    name: "transfer_conserves_lamports",
    fqn: "SvmModel.Execution.transfer_conserves_lamports",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Lamport conservation",
    summary: "from'.lamports + to'.lamports = fromAcct.lamports + toAcct.lamports",
  }),
  Object.freeze({
    name: "transfer_requires_owner",
    fqn: "SvmModel.Execution.transfer_requires_owner",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Account ownership",
    summary: "debitCreditTransfer succeeds only when callerProgram = fromAcct.owner",
  }),
  Object.freeze({
    name: "transfer_requires_signer",
    fqn: "SvmModel.Execution.transfer_requires_signer",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Signer enforcement",
    summary: "debitCreditTransfer succeeds only when fromAcct.isSigner = true",
  }),
  Object.freeze({
    name: "transfer_requires_writable",
    fqn: "SvmModel.Execution.transfer_requires_writable",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Writability enforcement",
    summary: "debitCreditTransfer succeeds only when both source and destination are writable",
  }),
  Object.freeze({
    name: "transfer_rejects_overdraft",
    fqn: "SvmModel.Execution.transfer_rejects_overdraft",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "No overdraft",
    summary: "amount > fromAcct.lamports forces debitCreditTransfer = none",
  }),
  Object.freeze({
    name: "transfer_rejects_executable",
    fqn: "SvmModel.Execution.transfer_rejects_executable",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Executable immutability",
    summary: "executable source or destination forces debitCreditTransfer = none",
  }),
  Object.freeze({
    name: "non_owner_cannot_mutate_data",
    fqn: "SvmModel.Execution.non_owner_cannot_mutate_data",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Account ownership",
    summary: "callerProgram != acct.owner forces mutateAccountData = none",
  }),
  Object.freeze({
    name: "readonly_account_immutable",
    fqn: "SvmModel.Execution.readonly_account_immutable",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Writability enforcement",
    summary: "acct.isWritable = false forces mutateAccountData = none",
  }),
  Object.freeze({
    name: "executable_account_immutable",
    fqn: "SvmModel.Execution.executable_account_immutable",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Executable immutability",
    summary: "acct.executable = true forces mutateAccountData = none",
  }),
  Object.freeze({
    name: "mutate_data_preserves_lamports",
    fqn: "SvmModel.Execution.mutate_data_preserves_lamports",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Lamport conservation",
    summary: "mutateAccountData leaves acct.lamports unchanged",
  }),
  Object.freeze({
    name: "cpi_no_signer_escalation",
    fqn: "SvmModel.Execution.cpi_no_signer_escalation",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "CPI privilege non-escalation",
    summary: "cpiInvoke grants isSigner = true only when callerMeta.isSigner = true",
  }),
  Object.freeze({
    name: "cpi_no_writable_escalation",
    fqn: "SvmModel.Execution.cpi_no_writable_escalation",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "CPI privilege non-escalation",
    summary: "cpiInvoke grants isWritable = true only when callerMeta.isWritable = true",
  }),
  Object.freeze({
    name: "runIx_conserves_total_lamports",
    fqn: "SvmModel.Execution.runIx_conserves_total_lamports",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Lamport conservation",
    summary: "every single SvmIx transition preserves totalLamports across all accounts",
  }),
  Object.freeze({
    name: "batch_conserves_total_lamports",
    fqn: "SvmModel.Execution.batch_conserves_total_lamports",
    module: "SvmModel.Execution",
    file: "SvmModel/Execution.lean",
    rule: "Lamport conservation",
    summary: "induction over List SvmIx: runIxBatch preserves totalLamports across all accounts",
  }),
  Object.freeze({
    name: "transferLamports_refines",
    fqn: "SvmModel.Transfer.transferLamports_refines",
    module: "SvmModel.Transfer",
    file: "SvmModel/Transfer.lean",
    rule: "u64 lamport transfer",
    summary: "transferLamports ... = some r → debitCreditTransfer ... = some r",
  }),
  Object.freeze({
    name: "transferLamports_of_model",
    fqn: "SvmModel.Transfer.transferLamports_of_model",
    module: "SvmModel.Transfer",
    file: "SvmModel/Transfer.lean",
    rule: "u64 lamport transfer",
    summary: "distinct keys and toAcct.lamports + amount ≤ u64Max → transferLamports = debitCreditTransfer",
  }),
  Object.freeze({
    name: "transferLamports_conserves",
    fqn: "SvmModel.Transfer.transferLamports_conserves",
    module: "SvmModel.Transfer",
    file: "SvmModel/Transfer.lean",
    rule: "Lamport conservation",
    summary: "transferLamports ... = some (from', to') → from'.lamports + to'.lamports = from.lamports + to.lamports",
  }),
  Object.freeze({
    name: "transferLamports_rejects_self",
    fqn: "SvmModel.Transfer.transferLamports_rejects_self",
    module: "SvmModel.Transfer",
    file: "SvmModel/Transfer.lean",
    rule: "u64 lamport transfer",
    summary: "fromAcct.pubkey = toAcct.pubkey → transferLamports ... = none",
  }),
  Object.freeze({
    name: "transferLamports_rejects_overflow",
    fqn: "SvmModel.Transfer.transferLamports_rejects_overflow",
    module: "SvmModel.Transfer",
    file: "SvmModel/Transfer.lean",
    rule: "u64 lamport transfer",
    summary: "u64Max < toAcct.lamports + amount → transferLamports ... = none",
  }),
]);
