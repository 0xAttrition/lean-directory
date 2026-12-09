/**
 * @leansvm/vault-specs
 * Pure ESM metadata, exploit-mutation catalog, and configuration evaluator
 * for the VaultSpecs Lean 4 formal verification library.
 * Runs in Node 24 and Cloudflare Workers with zero runtime dependencies.
 */

export const LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0";

export const VAULT_SPECS = Object.freeze([
  Object.freeze({
    id: "token-vault",
    contract: "TokenVault",
    leanModule: "VaultSpecs.TokenVault",
    leanFile: "VaultSpecs/TokenVault.lean",
    anchorFile: "anchor/token_vault.rs",
    plainEnglish:
      "Guarded SOL/SPL vault PDA with permissionless deposits, authority-signed withdrawals, and an emergency freeze switch.",
    stateFields: Object.freeze(["authority", "balance", "locked"]),
    instructions: Object.freeze(["deposit", "withdraw", "lock"]),
    theorems: Object.freeze([
      Object.freeze({
        name: "withdraw_requires_authority",
        qualifiedName: "VaultSpecs.TokenVault.withdraw_requires_authority",
        summary: "Every successful withdrawal must be signed by the vault authority.",
        anchorCheck: "require_keys_eq!(ctx.accounts.signer.key(), vault.authority, VaultError::Unauthorized)",
      }),
      Object.freeze({
        name: "withdraw_conserves_total",
        qualifiedName: "VaultSpecs.TokenVault.withdraw_conserves_total",
        summary: "Remaining vault balance plus payout equals the pre-withdrawal vault balance.",
        anchorCheck: "vault.balance = vault.balance.checked_sub(amount)?",
      }),
      Object.freeze({
        name: "deposit_preserves_authority",
        qualifiedName: "VaultSpecs.TokenVault.deposit_preserves_authority",
        summary: "Depositing funds never changes the vault authority pubkey.",
        anchorCheck: "deposit mutates only vault.balance",
      }),
      Object.freeze({
        name: "locked_vault_blocks_withdraw",
        qualifiedName: "VaultSpecs.TokenVault.locked_vault_blocks_withdraw",
        summary: "A locked vault rejects every withdrawal attempt, even from the authority.",
        anchorCheck: "require!(!vault.locked, VaultError::VaultLocked)",
      }),
      Object.freeze({
        name: "withdraw_never_overdraws",
        qualifiedName: "VaultSpecs.TokenVault.withdraw_never_overdraws",
        summary: "A withdrawal never pays out more than the vault balance or inflates balance.",
        anchorCheck: "require!(amount <= vault.balance, VaultError::InsufficientFunds)",
      }),
      Object.freeze({
        name: "deposit_then_withdraw_roundtrip",
        qualifiedName: "VaultSpecs.TokenVault.deposit_then_withdraw_roundtrip",
        summary: "Depositing and withdrawing the same amount on an unlocked vault restores the exact state.",
        anchorCheck: "checked_add(amount) followed by checked_sub(amount)",
      }),
    ]),
  }),
  Object.freeze({
    id: "fee-splitter",
    contract: "FeeSplitter",
    leanModule: "VaultSpecs.FeeSplitter",
    leanFile: "VaultSpecs/FeeSplitter.lean",
    anchorFile: "anchor/fee_splitter.rs",
    plainEnglish:
      "Atomic two-way basis-point fee splitter that requires weights to sum to 10,000 bps and routes integer-division dust to treasury.",
    stateFields: Object.freeze(["treasuryBps", "creatorBps", "pool", "treasury", "creator"]),
    instructions: Object.freeze(["split", "splitRound", "runSplitRounds"]),
    theorems: Object.freeze([
      Object.freeze({
        name: "split_bps_sum_valid",
        qualifiedName: "VaultSpecs.FeeSplitter.split_bps_sum_valid",
        summary: "A split succeeds only when treasuryBps + creatorBps equals 10,000.",
        anchorCheck: "require!((splitter.treasury_bps as u128) + (splitter.creator_bps as u128) == BPS_DENOM)",
      }),
      Object.freeze({
        name: "split_never_overpays",
        qualifiedName: "VaultSpecs.FeeSplitter.split_never_overpays",
        summary: "Base floor payouts to treasury and creator never exceed the input pool.",
        anchorCheck: "treasury_base + creator_share <= pool",
      }),
      Object.freeze({
        name: "split_conserves_lamports",
        qualifiedName: "VaultSpecs.FeeSplitter.split_conserves_lamports",
        summary: "Every lamport in the pool is conserved across treasury (including rounding dust) and creator.",
        anchorCheck: "dust = pool.checked_sub(treasury_base + creator_share)?; treasury += treasury_base + dust",
      }),
      Object.freeze({
        name: "zero_pool_noop",
        qualifiedName: "VaultSpecs.FeeSplitter.zero_pool_noop",
        summary: "Splitting an empty pool with valid basis points leaves state unchanged.",
        anchorCheck: "pool == 0 produces 0 payouts and leaves balances equal",
      }),
      Object.freeze({
        name: "split_empties_pool",
        qualifiedName: "VaultSpecs.FeeSplitter.split_empties_pool",
        summary: "A successful split empties the staging pool to zero without reducing recipient balances.",
        anchorCheck: "splitter.pool = 0 with checked_add on treasury and creator",
      }),
      Object.freeze({
        name: "split_multi_round_conserves_lamports",
        qualifiedName: "VaultSpecs.FeeSplitter.split_multi_round_conserves_lamports",
        summary: "Arbitrary sequences of fee-collection rounds conserve every incoming lamport across treasury and creator.",
        anchorCheck: "repeated split calls preserve pool + treasury + creator = initial + sum(batches)",
      }),
    ]),
  }),
  Object.freeze({
    id: "escrow",
    contract: "Escrow",
    leanModule: "VaultSpecs.Escrow",
    leanFile: "VaultSpecs/Escrow.lean",
    anchorFile: "anchor/escrow.rs",
    plainEnglish:
      "Two-party atomic swap escrow: the taker must pay exactly the agreed amount to settle, settlement is single-use and exclusive with cancellation, and a maker cancel refunds both sides.",
    stateFields: Object.freeze([
      "maker",
      "taker",
      "makerDeposit",
      "takerAmount",
      "takerDeposit",
      "settled",
      "cancelled",
    ]),
    instructions: Object.freeze(["settle", "cancel"]),
    theorems: Object.freeze([
      Object.freeze({
        name: "settle_requires_agreed_payment",
        qualifiedName: "VaultSpecs.Escrow.settle_requires_agreed_payment",
        summary: "Settlement needs the taker's signature and takerDeposit + payment == takerAmount; the maker receives takerAmount and the taker the maker deposit.",
        anchorCheck: "taker_deposit.checked_add(payment) == Some(taker_amount), else EscrowError::WrongPayment",
      }),
      Object.freeze({
        name: "settle_conserves_value",
        qualifiedName: "VaultSpecs.Escrow.settle_conserves_value",
        summary: "Escrow balances plus the taker's payment equal the remaining balances plus both payouts.",
        anchorCheck: "to_maker = taker_deposit + payment; to_taker = maker_deposit; deposits zeroed",
      }),
      Object.freeze({
        name: "cancel_refunds_both_parties",
        qualifiedName: "VaultSpecs.Escrow.cancel_refunds_both_parties",
        summary: "Cancellation requires the maker signature, refunds the maker deposit to the maker and any taker deposit to the taker, and leaves no deposit locked.",
        anchorCheck: "refund_to_maker = maker_deposit; refund_to_taker = taker_deposit; both zeroed",
      }),
      Object.freeze({
        name: "cancel_conserves_value",
        qualifiedName: "VaultSpecs.Escrow.cancel_conserves_value",
        summary: "Cancellation conserves value across remaining escrow fields and both refunds.",
        anchorCheck: "maker_deposit + taker_deposit = refund_to_maker + refund_to_taker",
      }),
      Object.freeze({
        name: "no_double_settle",
        qualifiedName: "VaultSpecs.Escrow.no_double_settle",
        summary: "Once settled, every subsequent settle call is rejected.",
        anchorCheck: "require!(!escrow.settled, EscrowError::AlreadySettled)",
      }),
      Object.freeze({
        name: "no_settle_after_cancel",
        qualifiedName: "VaultSpecs.Escrow.no_settle_after_cancel",
        summary: "Once cancelled, settlement is permanently blocked.",
        anchorCheck: "require!(!escrow.cancelled, EscrowError::AlreadyCancelled)",
      }),
      Object.freeze({
        name: "no_cancel_after_settle",
        qualifiedName: "VaultSpecs.Escrow.no_cancel_after_settle",
        summary: "Once settled, cancellation is permanently blocked.",
        anchorCheck: "require!(!escrow.settled, EscrowError::AlreadySettled) in cancel",
      }),
    ]),
  }),
  Object.freeze({
    id: "timelock-vault",
    contract: "TimeLockVault",
    leanModule: "VaultSpecs.TimeLockVault",
    leanFile: "VaultSpecs/TimeLockVault.lean",
    anchorFile: "anchor/timelock_vault.rs",
    plainEnglish:
      "Slot-based token vesting vault: linear vesting from startSlot to endSlot, zero claims before the cliff, beneficiary-only payouts, capped at total allocation.",
    stateFields: Object.freeze([
      "beneficiary",
      "authority",
      "totalAllocation",
      "claimed",
      "startSlot",
      "cliffSlot",
      "endSlot",
    ]),
    instructions: Object.freeze(["vestedAt", "claim"]),
    theorems: Object.freeze([
      Object.freeze({
        name: "no_claim_before_cliff",
        qualifiedName: "VaultSpecs.TimeLockVault.no_claim_before_cliff",
        summary: "Every claim attempt before cliffSlot is rejected regardless of signer or amount.",
        anchorCheck: "require!(current_slot >= vault.cliff_slot, TimeLockError::CliffNotReached)",
      }),
      Object.freeze({
        name: "vested_bounded_by_total",
        qualifiedName: "VaultSpecs.TimeLockVault.vested_bounded_by_total",
        summary: "The vested amount at any slot never exceeds totalAllocation.",
        anchorCheck: "linear_vested caps output at vault.total_allocation when current_slot >= end_slot",
      }),
      Object.freeze({
        name: "claim_requires_beneficiary",
        qualifiedName: "VaultSpecs.TimeLockVault.claim_requires_beneficiary",
        summary: "Every successful claim must be signed by vault.beneficiary.",
        anchorCheck: "require_keys_eq!(ctx.accounts.beneficiary.key(), vault.beneficiary, TimeLockError::UnauthorizedBeneficiary)",
      }),
      Object.freeze({
        name: "claimed_never_exceeds_vested",
        qualifiedName: "VaultSpecs.TimeLockVault.claimed_never_exceeds_vested",
        summary: "Cumulative claimed tokens never exceed vestedAt(currentSlot) or totalAllocation.",
        anchorCheck: "require!(next_claimed <= vested, TimeLockError::ExceedsVested)",
      }),
      Object.freeze({
        name: "full_vest_at_end_slot",
        qualifiedName: "VaultSpecs.TimeLockVault.full_vest_at_end_slot",
        summary: "For any valid schedule (startSlot < endSlot, cliffSlot <= endSlot), reaching endSlot vests 100% of totalAllocation.",
        anchorCheck: "initialize rejects start_slot >= end_slot or cliff_slot > end_slot; linear_vested returns total_allocation at end_slot",
      }),
      Object.freeze({
        name: "nothing_vests_before_start",
        qualifiedName: "VaultSpecs.TimeLockVault.nothing_vests_before_start",
        summary: "Nothing vests at or before startSlot, whatever the cliff or end slot.",
        anchorCheck: "linear_vested returns 0 when current_slot <= start_slot",
      }),
      Object.freeze({
        name: "vested_never_ahead_of_schedule",
        qualifiedName: "VaultSpecs.TimeLockVault.vested_never_ahead_of_schedule",
        summary: "vestedAt * (endSlot - startSlot) <= totalAllocation * (currentSlot - startSlot): vesting never runs ahead of the linear schedule from startSlot.",
        anchorCheck: "linear_vested = total_allocation * (current_slot - start_slot) / (end_slot - start_slot)",
      }),
      Object.freeze({
        name: "claim_preserves_schedule",
        qualifiedName: "VaultSpecs.TimeLockVault.claim_preserves_schedule",
        summary: "Claiming vested tokens leaves beneficiary, authority, totalAllocation, startSlot, cliffSlot, and endSlot immutable.",
        anchorCheck: "claim mutates only vault.claimed",
      }),
    ]),
  }),
  Object.freeze({
    id: "token-vault-traces",
    contract: "TokenVaultTraces",
    leanModule: "VaultSpecs.Traces",
    leanFile: "VaultSpecs/Traces.lean",
    anchorFile: "anchor/token_vault.rs",
    plainEnglish:
      "Multi-step trace induction proofs verifying TokenVault authority immutability, solvency conservation, and permanent locking across arbitrary instruction sequences.",
    stateFields: Object.freeze(["vault", "totalDeposited", "totalWithdrawn"]),
    instructions: Object.freeze(["step", "runTrace"]),
    theorems: Object.freeze([
      Object.freeze({
        name: "vault_trace_preserves_authority",
        qualifiedName: "VaultSpecs.Traces.vault_trace_preserves_authority",
        summary: "Across any arbitrary list of deposits, withdrawals, and locks, vault.authority never changes.",
        anchorCheck: "deposit, withdraw, and lock never overwrite vault.authority",
      }),
      Object.freeze({
        name: "vault_trace_conserves_solvency",
        qualifiedName: "VaultSpecs.Traces.vault_trace_conserves_solvency",
        summary: "Across any instruction history, balance + totalWithdrawn equals totalDeposited.",
        anchorCheck: "checked_add in deposit and checked_sub in withdraw preserve solvency invariant",
      }),
      Object.freeze({
        name: "vault_trace_lock_is_permanent",
        qualifiedName: "VaultSpecs.Traces.vault_trace_lock_is_permanent",
        summary: "Once locked, no subsequent sequence of instructions can unlock the vault or pay out another lamport.",
        anchorCheck: "vault.locked is monotonic true and withdraw enforces require!(!vault.locked)",
      }),
      Object.freeze({
        name: "vault_trace_total_withdrawn_le_deposited",
        qualifiedName: "VaultSpecs.Traces.vault_trace_total_withdrawn_le_deposited",
        summary: "Cumulative withdrawals across any valid trace never exceed cumulative deposits.",
        anchorCheck: "solvency invariant bounds cumulative payouts by cumulative deposits",
      }),
    ]),
  }),
]);

export const VAULT_MUTATIONS = Object.freeze([
  Object.freeze({
    id: "skip_signer_check",
    contract: "TokenVault",
    label: "Skip Authority Signer Check",
    plainEnglish:
      "Drops the `signer == v.authority` check in `withdraw`, letting any wallet drain an unlocked vault.",
    safeLine: "  if !v.locked && signer == v.authority && amount <= v.balance then",
    buggyLine: "  if !v.locked && amount <= v.balance then",
    brokenTheorem: "VaultSpecs.TokenVault.withdraw_requires_authority",
    affectedTheorems: Object.freeze([
      "VaultSpecs.TokenVault.withdraw_requires_authority",
    ]),
    mutationFile: "mutations/skip_signer_check.lean",
    kernelError: [
      "mutations/skip_signer_check.lean:53:10: error: Invalid projection: Projections extract constructor fields for one-constructor inductive types. The expression",
      "  hcond.left",
      "has type `v.locked = false` which has no fields.",
    ].join("\n"),
    anchorImpact:
      "anchor/token_vault.rs: omitting `require_keys_eq!(ctx.accounts.signer.key(), vault.authority)` lets any arbitrary signer drain the vault PDA.",
  }),
  Object.freeze({
    id: "bps_exceeds_10000",
    contract: "FeeSplitter",
    label: "Allow Basis Points Sum != 10,000",
    plainEnglish:
      "Checks each basis-point weight <= 10,000 individually instead of requiring `treasuryBps + creatorBps == 10000`, allowing splits up to 20,000 bps (200%).",
    safeLine: "  if s.treasuryBps + s.creatorBps == BPS_DENOM then",
    buggyLine: "  if s.treasuryBps <= BPS_DENOM && s.creatorBps <= BPS_DENOM then",
    brokenTheorem: "VaultSpecs.FeeSplitter.split_bps_sum_valid",
    affectedTheorems: Object.freeze([
      "VaultSpecs.FeeSplitter.split_bps_sum_valid",
      "VaultSpecs.FeeSplitter.zero_pool_noop",
    ]),
    mutationFile: "mutations/bps_exceeds_10000.lean",
    kernelError: [
      "mutations/bps_exceeds_10000.lean:68:24: error: Application type mismatch: The argument",
      "  hcond",
      "has type",
      "  (decide (s.treasuryBps ≤ BPS_DENOM) && decide (s.creatorBps ≤ BPS_DENOM)) = true",
      "but is expected to have type",
      "  (s.treasuryBps + s.creatorBps == BPS_DENOM) = true",
    ].join("\n"),
    anchorImpact:
      "anchor/fee_splitter.rs: checking `treasury_bps <= 10_000` and `creator_bps <= 10_000` separately lets weights sum to 12,000 bps, underflowing `pool.checked_sub(treasury_base + creator_share)` or overpaying the pool.",
  }),
  Object.freeze({
    id: "leak_rounding_dust",
    contract: "FeeSplitter",
    label: "Drop Integer-Division Rounding Dust",
    plainEnglish:
      "Credits `treasuryBase` without the integer-division remainder `dust`, permanently stranding up to 1 lamport in the program account on every non-divisible split.",
    safeLine: "      treasury := s.treasury + treasuryBase + dust",
    buggyLine: "      treasury := s.treasury + treasuryBase",
    brokenTheorem: "VaultSpecs.FeeSplitter.split_conserves_lamports",
    affectedTheorems: Object.freeze([
      "VaultSpecs.FeeSplitter.split_conserves_lamports",
      "VaultSpecs.FeeSplitter.split_empties_pool",
    ]),
    mutationFile: "mutations/leak_rounding_dust.lean",
    kernelError: [
      "mutations/leak_rounding_dust.lean:92:4: error: omega could not prove the goal:",
      "a possible counterexample may satisfy the constraints",
      "  a - b - c ≥ 1",
      "where",
      " a := ↑s.pool",
      " b := ↑tb",
      " c := ↑cs",
    ].join("\n"),
    anchorImpact:
      "anchor/fee_splitter.rs: omitting `dust = pool - (treasury_base + creator_share)` leaves 1 lamport stranded per split (e.g., pool = 1 lamport at 5000/5000 bps pays 0 to both accounts).",
  }),
  Object.freeze({
    id: "escrow_double_claim",
    contract: "Escrow",
    label: "Skip Already-Settled Escrow Guard",
    plainEnglish:
      "Omits the `!e.settled` check in `settle`, letting the taker replay settlement against an already-settled escrow account.",
    safeLine: "  if !e.settled && !e.cancelled && signer == e.taker && e.takerDeposit + payment == e.takerAmount then",
    buggyLine: "  if !e.cancelled && signer == e.taker && e.takerDeposit + payment == e.takerAmount then",
    brokenTheorem: "VaultSpecs.Escrow.no_double_settle",
    affectedTheorems: Object.freeze([
      "VaultSpecs.Escrow.no_double_settle",
    ]),
    mutationFile: "mutations/escrow_double_claim.lean",
    kernelError: [
      "mutations/escrow_double_claim.lean:132:2: error: unsolved goals",
      "case isTrue",
      "e : EscrowState",
      "s1 s2 : Pubkey",
      "p1 p2 : Nat",
      "res : SettleResult",
      "h✝ : (!e.cancelled && s1 == e.taker && e.takerDeposit + p1 == e.takerAmount) = true",
    ].join("\n"),
    anchorImpact:
      "anchor/escrow.rs: removing `require!(!escrow.settled, EscrowError::AlreadySettled)` allows repeated settlement calls and double-claim replays if vault balance or CPI hooks remain active.",
  }),
  Object.freeze({
    id: "early_cliff_drain",
    contract: "TimeLockVault",
    label: "Skip Cliff Unlock Slot Guard",
    plainEnglish:
      "Drops the `currentSlot >= v.cliffSlot` guard in `claim`, allowing the beneficiary to withdraw linearly accrued tokens before the cliff unlocks.",
    safeLine:
      "  if currentSlot >= v.cliffSlot && signer == v.beneficiary && v.claimed + amount <= linearVested v currentSlot then",
    buggyLine:
      "  if signer == v.beneficiary && v.claimed + amount <= linearVested v currentSlot then",
    brokenTheorem: "VaultSpecs.TimeLockVault.no_claim_before_cliff",
    affectedTheorems: Object.freeze([
      "VaultSpecs.TimeLockVault.no_claim_before_cliff",
      "VaultSpecs.TimeLockVault.claim_requires_beneficiary",
      "VaultSpecs.TimeLockVault.claimed_never_exceeds_vested",
    ]),
    mutationFile: "mutations/early_cliff_drain.lean",
    kernelError: [
      "mutations/early_cliff_drain.lean:75:48: error: unsolved goals",
      "v : TimeLockState",
      "signer : Pubkey",
      "currentSlot amount : Nat",
      "hbefore : currentSlot < v.cliffSlot",
      "hnotge : ¬v.cliffSlot ≤ currentSlot",
      "⊢ signer = v.beneficiary → linearVested v currentSlot < v.claimed + amount",
    ].join("\n"),
    anchorImpact:
      "anchor/timelock_vault.rs: omitting `require!(current_slot >= vault.cliff_slot, TimeLockError::CliffNotReached)` lets the beneficiary drain tokens during the lockup period.",
  }),
  Object.freeze({
    id: "fee_splitter_zero_share",
    contract: "FeeSplitter",
    label: "Drop Creator Payout Share",
    plainEnglish:
      "Leaves `creator := s.creator` without adding `creatorShare` while draining `pool`, zeroing creator earnings and breaking multi-round lamport conservation.",
    safeLine: "      creator := s.creator + creatorShare",
    buggyLine: "      creator := s.creator",
    brokenTheorem: "VaultSpecs.FeeSplitter.split_conserves_lamports",
    affectedTheorems: Object.freeze([
      "VaultSpecs.FeeSplitter.split_conserves_lamports",
      "VaultSpecs.FeeSplitter.split_empties_pool",
    ]),
    mutationFile: "mutations/fee_splitter_zero_share.lean",
    kernelError: [
      "mutations/fee_splitter_zero_share.lean:92:4: error: omega could not prove the goal:",
      "a possible counterexample may satisfy the constraints",
      "  b ≥ 1",
      "  a + b + e ≥ 0",
      "where",
      " b := ↑cs",
    ].join("\n"),
    anchorImpact:
      "anchor/fee_splitter.rs: omitting `splitter.creator.checked_add(creator_payout)` drops creator payouts to zero and breaks multi-round lamport accounting.",
  }),
  Object.freeze({
    id: "escrow_short_payment",
    contract: "Escrow",
    label: "Settle Without the Agreed Payment",
    plainEnglish:
      "Drops the `e.takerDeposit + payment == e.takerAmount` check in `settle`, so the taker can take the maker deposit while paying less than the agreed amount, even 0.",
    safeLine: "  if !e.settled && !e.cancelled && signer == e.taker && e.takerDeposit + payment == e.takerAmount then",
    buggyLine: "  if !e.settled && !e.cancelled && signer == e.taker then",
    brokenTheorem: "VaultSpecs.Escrow.settle_requires_agreed_payment",
    affectedTheorems: Object.freeze([
      "VaultSpecs.Escrow.settle_requires_agreed_payment",
    ]),
    mutationFile: "mutations/escrow_short_payment.lean",
    kernelError: [
      "mutations/escrow_short_payment.lean:77:22: error: Application type mismatch: The argument",
      "  hcond.right",
      "has type",
      "  signer = e.taker",
      "but is expected to have type",
      "  e.takerDeposit + payment = e.takerAmount",
    ].join("\n"),
    anchorImpact:
      "anchor/escrow.rs: settling without comparing the payment to `taker_amount` lets the taker receive the maker deposit for a short payment.",
  }),
  Object.freeze({
    id: "timelock_vest_from_zero",
    contract: "TimeLockVault",
    label: "Vest From Slot 0 Instead of startSlot",
    plainEnglish:
      "Computes `totalAllocation * currentSlot / endSlot`, vesting from slot 0 instead of `startSlot`; at mainnet slot numbers most of the allocation is vested the moment the schedule starts.",
    safeLine: "    (v.totalAllocation * (currentSlot - v.startSlot)) / (v.endSlot - v.startSlot)",
    buggyLine: "    (v.totalAllocation * currentSlot) / v.endSlot",
    brokenTheorem: "VaultSpecs.TimeLockVault.vested_never_ahead_of_schedule",
    affectedTheorems: Object.freeze([
      "VaultSpecs.TimeLockVault.vested_never_ahead_of_schedule",
    ]),
    mutationFile: "mutations/timelock_vest_from_zero.lean",
    kernelError: [
      "mutations/timelock_vest_from_zero.lean:154:8: error: Type mismatch",
      "  Nat.div_mul_le_self ?m.50 ?m.51",
      "has type",
      "  ?m.50 / ?m.51 * ?m.51 ≤ ?m.50",
      "but is expected to have type",
      "  v.totalAllocation * currentSlot / v.endSlot * (v.endSlot - v.startSlot) ≤",
      "    v.totalAllocation * (currentSlot - v.startSlot)",
    ].join("\n"),
    anchorImpact:
      "anchor/timelock_vault.rs: dividing by `end_slot` instead of `end_slot - start_slot` releases about 83% of a one-year schedule at a one-day cliff at current mainnet slots.",
  }),
]);

const MUTATION_BY_ID = new Map(VAULT_MUTATIONS.map((m) => [m.id, m]));

/**
 * Total proven theorem count computed directly from VAULT_SPECS.
 */
export const THEOREM_COUNT = VAULT_SPECS.reduce((acc, spec) => acc + spec.theorems.length, 0);

/**
 * Normalize either an array of active mutation IDs or a `{ [id]: boolean }` toggle object.
 * Unknown mutation IDs are rejected from `ids` and reported in `unknownIds`.
 */
function parseMutationInput(input) {
  if (!input) {
    return { ids: [], unknownIds: [] };
  }
  if (Array.isArray(input)) {
    const seen = new Set();
    const seenUnknown = new Set();
    const ids = [];
    const unknownIds = [];
    for (const raw of input) {
      if (typeof raw !== "string") {
        continue;
      }
      if (MUTATION_BY_ID.has(raw)) {
        if (!seen.has(raw)) {
          seen.add(raw);
          ids.push(raw);
        }
      } else if (!seenUnknown.has(raw)) {
        seenUnknown.add(raw);
        unknownIds.push(raw);
      }
    }
    return { ids, unknownIds };
  }
  if (typeof input === "object") {
    const ids = [];
    const unknownIds = [];
    for (const mutation of VAULT_MUTATIONS) {
      if (Boolean(input[mutation.id])) {
        ids.push(mutation.id);
      }
    }
    for (const [key, val] of Object.entries(input)) {
      if (Boolean(val) && !MUTATION_BY_ID.has(key)) {
        unknownIds.push(key);
      }
    }
    return { ids, unknownIds };
  }
  return { ids: [], unknownIds: [] };
}

/**
 * Build a readable Lean 4 snippet showing the exact lines active under the chosen mutation set.
 */
function renderLeanSource(activeSet) {
  const skipSigner = activeSet.has("skip_signer_check");
  const bpsExceeds = activeSet.has("bps_exceeds_10000");
  const leakDust = activeSet.has("leak_rounding_dust");
  const doubleClaim = activeSet.has("escrow_double_claim");
  const earlyCliff = activeSet.has("early_cliff_drain");
  const zeroShare = activeSet.has("fee_splitter_zero_share");
  const shortPay = activeSet.has("escrow_short_payment");
  const vestFromZero = activeSet.has("timelock_vest_from_zero");

  const withdrawGuard = skipSigner
    ? "  -- BUG [skip_signer_check]: missing `signer == v.authority`\n  if !v.locked && amount <= v.balance then"
    : "  if !v.locked && signer == v.authority && amount <= v.balance then";

  const bpsGuard = bpsExceeds
    ? "  -- BUG [bps_exceeds_10000]: per-field check allows sum > 10000\n  if s.treasuryBps <= BPS_DENOM && s.creatorBps <= BPS_DENOM then"
    : "  if s.treasuryBps + s.creatorBps == BPS_DENOM then";

  const treasuryLine = leakDust
    ? "      -- BUG [leak_rounding_dust]: drops integer-division remainder `dust`\n      treasury := s.treasury + treasuryBase"
    : "      treasury := s.treasury + treasuryBase + dust";

  const creatorLine = zeroShare
    ? "      -- BUG [fee_splitter_zero_share]: drops `creatorShare` payout\n      creator := s.creator"
    : "      creator := s.creator + creatorShare";

  const settleGuard = [
    doubleClaim ? "  -- BUG [escrow_double_claim]: missing `!e.settled` replay guard" : null,
    shortPay ? "  -- BUG [escrow_short_payment]: missing agreed-payment check" : null,
    `  if ${doubleClaim ? "" : "!e.settled && "}!e.cancelled && signer == e.taker${shortPay ? "" : " && e.takerDeposit + payment == e.takerAmount"} then`,
  ].filter(Boolean).join("\n");

  const vestLine = vestFromZero
    ? "    -- BUG [timelock_vest_from_zero]: vests from slot 0, not startSlot\n    (v.totalAllocation * currentSlot) / v.endSlot"
    : "    (v.totalAllocation * (currentSlot - v.startSlot)) / (v.endSlot - v.startSlot)";

  const claimGuard = earlyCliff
    ? "  -- BUG [early_cliff_drain]: missing `currentSlot >= v.cliffSlot` cliff guard\n  if signer == v.beneficiary && v.claimed + amount <= linearVested v currentSlot then"
    : "  if currentSlot >= v.cliffSlot && signer == v.beneficiary && v.claimed + amount <= linearVested v currentSlot then";

  return [
    `-- Generated by @leansvm/vault-specs (${LEAN_TOOLCHAIN})`,
    "def TokenVault.withdraw (v : VaultState) (signer : Pubkey) (amount : Nat) : Option WithdrawResult :=",
    withdrawGuard,
    "    some { vault := { v with balance := v.balance - amount }, paid := amount }",
    "  else",
    "    none",
    "",
    "def FeeSplitter.split (s : SplitterState) : Option SplitterState :=",
    bpsGuard,
    "    let treasuryBase := (s.pool * s.treasuryBps) / BPS_DENOM",
    "    let creatorShare := (s.pool * s.creatorBps) / BPS_DENOM",
    ...(leakDust ? [] : ["    let dust := s.pool - (treasuryBase + creatorShare)"]),
    "    some {",
    "      s with",
    "      pool := 0",
    treasuryLine,
    creatorLine,
    "    }",
    "  else",
    "    none",
    "",
    "def Escrow.settle (e : EscrowState) (signer : Pubkey) (payment : Nat) : Option SettleResult :=",
    settleGuard,
    "    some {",
    "      escrow := { e with makerDeposit := 0, takerDeposit := 0, settled := true }",
    "      toMaker := e.takerDeposit + payment",
    "      toTaker := e.makerDeposit",
    "    }",
    "  else",
    "    none",
    "",
    "def TimeLockVault.linearVested (v : TimeLockState) (currentSlot : Nat) : Nat :=",
    "  if currentSlot ≤ v.startSlot then",
    "    0",
    "  else if v.endSlot ≤ currentSlot then",
    "    v.totalAllocation",
    "  else",
    vestLine,
    "",
    "def TimeLockVault.claim (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat) : Option ClaimResult :=",
    claimGuard,
    "    some { vault := { v with claimed := v.claimed + amount }, paid := amount }",
    "  else",
    "    none",
  ].join("\n");
}

/**
 * Evaluate a vault configuration with zero or more exploit mutations toggled on.
 * Accepts either an array of mutation IDs (e.g. `["skip_signer_check"]`)
 * or a boolean toggle map (e.g. `{ skip_signer_check: true }`).
 */
export function evaluateVaultConfig(activeMutationIds = []) {
  const { ids, unknownIds } = parseMutationInput(activeMutationIds);
  const activeSet = new Set(ids);
  const activeBugs = ids.map((id) => MUTATION_BY_ID.get(id));

  const failedSet = new Set();
  for (const bug of activeBugs) {
    for (const thm of bug.affectedTheorems) {
      failedSet.add(thm);
    }
  }

  const failedTheorems = Array.from(failedSet);
  const theoremCount = THEOREM_COUNT;
  const passedCount = theoremCount - failedTheorems.length;
  const verified = activeBugs.length === 0;
  const leanSource = renderLeanSource(activeSet);
  const moduleList = VAULT_SPECS.map((s) => s.leanModule).join(", ");

  const kernelOutput = verified
    ? [
        `Lean 4 (${LEAN_TOOLCHAIN}) — VaultSpecs`,
        `Build completed successfully: ${theoremCount}/${theoremCount} theorems proved, 0 sorry, 0 custom axioms.`,
        `Modules verified: ${moduleList}.`,
      ].join("\n")
    : activeBugs
        .map(
          (bug) =>
            `[${bug.id}] FAILED ${bug.brokenTheorem}\n${bug.kernelError}`
        )
        .join("\n\n");

  return {
    verified,
    activeBugs,
    unknownMutationIds: unknownIds,
    leanSource,
    kernelOutput,
    theoremCount,
    passedCount,
    failedTheorems,
  };
}
