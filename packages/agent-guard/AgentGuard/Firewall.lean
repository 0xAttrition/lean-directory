/-
Pre-sign transaction firewall policy over classified top-level instructions.

The JS decoder (`src/tx-decoder.mjs`) turns serialized bytes into `ClassifiedIx` values;
`src/firewall.mjs` evaluates `violations` with the same rule order. Shared vectors in
`test/fixtures/firewall-vectors.json` are run through both and must agree.

What this models: lamports debited by top-level instructions from accounts the caller tracks
(either the debited account or any account the instruction names as its authority is tracked),
authority changes and initialisations, upgrades, closes, approvals, burns, unknown discriminants
and unlisted programs. A debit whose amount depends on on-chain state (closing an account, a
stake merge, rent paid for a reallocation or deployment) carries no amount until the caller
supplies one, and blocks while it is counted and unquantified. Not modelled: inner (CPI)
instructions, token amounts of non-native mints, network and priority fees.

Durable nonce: a transaction whose first instruction is System `AdvanceNonceAccount` uses the
nonce instead of a recent blockhash, so it does not expire after ~150 slots. A pre-signed
authority change or upgrade in such a transaction stays valid until the nonce advances.
https://solana.com/developers/guides/advanced/introduction-to-durable-nonces
-/
namespace AgentGuard.Firewall

/-- Solana's rent-exempt minimum for a 0-byte account; the floor never goes below it. -/
def rentExemptMinLamports : Nat := 890880

/-- Top-level instruction kinds. Names match the `kind` strings emitted by `src/tx-decoder.mjs`. -/
inductive IxKind where
  -- System program
  | createAccount | assign | transfer | createAccountWithSeed | advanceNonce | withdrawNonce
  | initializeNonce | authorizeNonce | allocate | allocateWithSeed | assignWithSeed
  | transferWithSeed | upgradeNonce | createAccountAllowPrefund
  -- BPF upgradeable loader (loader-v3)
  | loaderInitializeBuffer | loaderWrite | loaderDeploy | programUpgrade | loaderSetAuthority
  | loaderClose | loaderExtend | loaderSetAuthorityChecked
  -- Stake program
  | stakeInitialize | stakeAuthorize | stakeSetLockup | stakeWithdraw | stakeSplit | stakeMerge
  | stakeMove | stakeOther
  -- SPL Token and Token-2022
  | tokenInitMint | tokenInitAccount | tokenInitMultisig | tokenTransfer | tokenApprove
  | tokenRevoke | tokenSetAuthority | tokenBurn | tokenCloseAccount | tokenLamportWithdraw
  | tokenOther | tokenAuthorityInit | tokenReallocate | tokenCreateNativeMint
  -- InitializeAccount on an account the signer created for this token program in the same tx
  | tokenInitCreatedAccount
  -- Compute budget
  | computeBudget
  -- Recognised program, unrecognised or malformed instruction (fail closed)
  | unknownDiscriminant
  -- Any program this firewall does not decode
  | opaqueProgram
  deriving Repr, DecidableEq

/-- Kinds that can move lamports out of `source` (and, for deploy and upgrade, out of a buffer
or ProgramData account listed among the controllers). -/
def isDebit : IxKind → Bool
  | .createAccount | .transfer | .createAccountWithSeed | .withdrawNonce | .transferWithSeed
  | .createAccountAllowPrefund | .loaderDeploy | .programUpgrade | .loaderClose | .loaderExtend
  | .stakeWithdraw
  | .stakeSplit | .stakeMerge | .stakeMove | .tokenTransfer | .tokenCloseAccount
  | .tokenLamportWithdraw | .tokenReallocate | .tokenCreateNativeMint => true
  | _ => false

/-- Kinds that grant or replace who controls an existing account, mint, nonce, stake account or
program. `CreateAccountAllowPrefund` assigns an owner to an account that may already hold
lamports, so it is listed. Stake `Split` copies the source's authorities onto a destination that
may already hold lamports, so it is listed. Token `Revoke` only removes a delegate. -/
def isAuthorityChange : IxKind → Bool
  | .assign | .authorizeNonce | .allocateWithSeed | .assignWithSeed | .createAccountAllowPrefund
  | .loaderSetAuthority | .loaderSetAuthorityChecked | .stakeAuthorize | .stakeSetLockup
  | .stakeSplit | .tokenSetAuthority => true
  | _ => false

/-- Kinds that establish authorities on a mint, buffer, program, nonce or stake account, or on a
token account the signer did not create in the same transaction. -/
def isAuthorityInit : IxKind → Bool
  | .initializeNonce | .loaderInitializeBuffer | .loaderDeploy | .stakeInitialize
  | .tokenInitMint | .tokenInitAccount | .tokenInitMultisig | .tokenAuthorityInit => true
  | _ => false

def isProgramUpgrade : IxKind → Bool
  | .programUpgrade => true
  | _ => false

/-- Kinds that close an account or sweep its lamports to a destination. -/
def isCloseOrSweep : IxKind → Bool
  | .loaderClose | .tokenCloseAccount | .tokenLamportWithdraw | .stakeMerge => true
  | _ => false

/-- Specification lists the theorems quantify over (the classification functions must agree). -/
def debitKinds : List IxKind :=
  [.createAccount, .transfer, .createAccountWithSeed, .withdrawNonce, .transferWithSeed,
   .createAccountAllowPrefund, .loaderDeploy, .programUpgrade, .loaderClose, .loaderExtend,
   .stakeWithdraw, .stakeSplit, .stakeMerge, .stakeMove, .tokenTransfer, .tokenCloseAccount,
   .tokenLamportWithdraw, .tokenReallocate, .tokenCreateNativeMint]

def authorityChangeKinds : List IxKind :=
  [.assign, .authorizeNonce, .allocateWithSeed, .assignWithSeed, .createAccountAllowPrefund,
   .loaderSetAuthority, .loaderSetAuthorityChecked, .stakeAuthorize, .stakeSetLockup,
   .stakeSplit, .tokenSetAuthority]

def authorityInitKinds : List IxKind :=
  [.initializeNonce, .loaderInitializeBuffer, .loaderDeploy, .stakeInitialize, .tokenInitMint,
   .tokenInitAccount, .tokenInitMultisig, .tokenAuthorityInit]

/-- One decoded top-level instruction.
`source`: the debited account (`none` if it sits behind an unresolved lookup table).
`controllers`: other resolved accounts whose tracking makes the debit count: authorities,
multisig signers, seed bases, and the buffer or ProgramData drained by a deploy or upgrade.
`unresolved`: some account of this instruction sits behind an unresolved lookup table.
`lamports`: amount debited; `none` when it depends on on-chain state nobody supplied. -/
structure ClassifiedIx where
  programId : String
  kind : IxKind
  source : Option String
  controllers : List String
  unresolved : Bool
  lamports : Option Nat
  deriving Repr, DecidableEq

/-- Decoded transaction plus caller facts. `owned` lists extra accounts whose debits count
(nonce, stake or token accounts, multisig authorities); the signer always counts. -/
structure DecodedTx where
  signer : String
  owned : List String
  signerBalance : Option Nat
  altResolved : Bool
  instructions : List ClassifiedIx
  deriving Repr

structure FirewallPolicy where
  maxOutflowLamports : Nat
  minRentFloorLamports : Nat
  allowedPrograms : List String
  enforceAllowlist : Bool
  blockAuthorityChanges : Bool
  blockAuthorityInit : Bool
  blockProgramUpgrades : Bool
  blockCloseAccount : Bool
  blockTokenApprovals : Bool
  blockTokenBurns : Bool
  blockUnresolvedAlt : Bool
  deriving Repr

/-- Defaults: every opt-out is deliberate. Only the programs this firewall decodes are allowed,
and the cap is zero until the caller sets one. Mirrors `FIREWALL_DEFAULT_POLICY` in JS. -/
def defaultPolicy : FirewallPolicy :=
  { maxOutflowLamports := 0, minRentFloorLamports := 890880,
    allowedPrograms := ["11111111111111111111111111111111",
      "ComputeBudget111111111111111111111111111111",
      "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
      "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb",
      "Stake11111111111111111111111111111111111111",
      "BPFLoaderUpgradeab1e11111111111111111111111"],
    enforceAllowlist := true, blockAuthorityChanges := true, blockAuthorityInit := true,
    blockProgramUpgrades := true, blockCloseAccount := true, blockTokenApprovals := true,
    blockTokenBurns := true, blockUnresolvedAlt := true }

inductive Rule where
  | nonceWithAdmin | unknownDiscriminant | unresolvedAlt | unresolvedDebitSource
  | unquantifiedDebit | programNotAllowed | authorityChange | authorityInit | programUpgrade
  | closeAccount | tokenApproval | tokenBurn | outflowCap | rentFloor
  deriving Repr, DecidableEq

def rentFloor (p : FirewallPolicy) : Nat := max p.minRentFloorLamports rentExemptMinLamports

def trackedAccounts (tx : DecodedTx) : List String := tx.signer :: tx.owned

/-- A debit counts against `accts` if its source or any of its controllers is in `accts`. -/
def counts (accts : List String) (ix : ClassifiedIx) : Prop :=
  isDebit ix.kind = true ∧
    ((∃ s, ix.source = some s ∧ s ∈ accts) ∨ ∃ c ∈ ix.controllers, c ∈ accts)

/-- Computable form, so `decide` can evaluate verdicts in emitted snippets. -/
instance (accts : List String) (ix : ClassifiedIx) : Decidable (counts accts ix) :=
  decidable_of_iff
    (isDebit ix.kind = true ∧
      ((ix.source.any fun s => decide (s ∈ accts)) = true ∨ ∃ c ∈ ix.controllers, c ∈ accts))
    (by unfold counts; cases ix.source <;> simp)

def debitFrom (accts : List String) (ix : ClassifiedIx) : Nat :=
  if counts accts ix then ix.lamports.getD 0 else 0

def outflowFrom (accts : List String) (ixs : List ClassifiedIx) : Nat :=
  (ixs.map (debitFrom accts)).sum

def ownedOutflow (tx : DecodedTx) : Nat := outflowFrom (trackedAccounts tx) tx.instructions

/-- Lamports leaving the signer's own account (rent check). -/
def signerDebit (signer : String) (ix : ClassifiedIx) : Nat :=
  if isDebit ix.kind = true ∧ ix.source = some signer then ix.lamports.getD 0 else 0

def signerOutflow (tx : DecodedTx) : Nat := (tx.instructions.map (signerDebit tx.signer)).sum

/-- Signer keeps the rent floor; with no balance supplied the signer may pay nothing. -/
def rentOk (p : FirewallPolicy) (tx : DecodedTx) : Prop :=
  match tx.signerBalance with
  | some b => signerOutflow tx + rentFloor p ≤ b
  | none => signerOutflow tx = 0

instance (p : FirewallPolicy) (tx : DecodedTx) : Decidable (rentOk p tx) := by
  unfold rentOk; split <;> infer_instance

/-- Violated rules, in the fixed order `src/firewall.mjs` reports them. -/
def violations (p : FirewallPolicy) (tx : DecodedTx) : List Rule :=
  let ixs := tx.instructions
  (if (∃ ix ∈ ixs, ix.kind = .advanceNonce) ∧
      (∃ ix ∈ ixs, isAuthorityChange ix.kind = true ∨ isAuthorityInit ix.kind = true ∨
        isProgramUpgrade ix.kind = true)
    then [Rule.nonceWithAdmin] else []) ++
  (if ∃ ix ∈ ixs, ix.kind = .unknownDiscriminant then [Rule.unknownDiscriminant] else []) ++
  (if p.blockUnresolvedAlt = true ∧ tx.altResolved = false then [Rule.unresolvedAlt] else []) ++
  (if ∃ ix ∈ ixs, isDebit ix.kind = true ∧ (ix.source = none ∨ ix.unresolved = true)
    then [Rule.unresolvedDebitSource] else []) ++
  (if ∃ ix ∈ ixs, counts (trackedAccounts tx) ix ∧ ix.lamports = none
    then [Rule.unquantifiedDebit] else []) ++
  (if p.enforceAllowlist = true ∧ ∃ ix ∈ ixs, ix.programId ∉ p.allowedPrograms
    then [Rule.programNotAllowed] else []) ++
  (if p.blockAuthorityChanges = true ∧ ∃ ix ∈ ixs, isAuthorityChange ix.kind = true
    then [Rule.authorityChange] else []) ++
  (if p.blockAuthorityInit = true ∧ ∃ ix ∈ ixs, isAuthorityInit ix.kind = true
    then [Rule.authorityInit] else []) ++
  (if p.blockProgramUpgrades = true ∧ ∃ ix ∈ ixs, isProgramUpgrade ix.kind = true
    then [Rule.programUpgrade] else []) ++
  (if p.blockCloseAccount = true ∧ ∃ ix ∈ ixs, isCloseOrSweep ix.kind = true
    then [Rule.closeAccount] else []) ++
  (if p.blockTokenApprovals = true ∧ ∃ ix ∈ ixs, ix.kind = .tokenApprove
    then [Rule.tokenApproval] else []) ++
  (if p.blockTokenBurns = true ∧ ∃ ix ∈ ixs, ix.kind = .tokenBurn then [Rule.tokenBurn] else []) ++
  (if p.maxOutflowLamports < ownedOutflow tx then [Rule.outflowCap] else []) ++
  (if ¬ rentOk p tx then [Rule.rentFloor] else [])

/-- `true` means no rule fired on the top-level instructions. -/
def evalFirewall (p : FirewallPolicy) (tx : DecodedTx) : Bool := (violations p tx).isEmpty

-- Generic helpers: they hold for any definition of `violations`, so a weakened rule makes the
-- public theorem that depends on it fail, not these.
private theorem blocked_of_mem {p : FirewallPolicy} {tx : DecodedTx} {r : Rule}
    (h : r ∈ violations p tx) : evalFirewall p tx = false := by
  unfold evalFirewall
  cases hv : violations p tx with
  | nil => rw [hv] at h; cases h
  | cons _ _ => rfl

private theorem not_mem_of_allowed {p : FirewallPolicy} {tx : DecodedTx}
    (h : evalFirewall p tx = true) (r : Rule) : r ∉ violations p tx := by
  unfold evalFirewall at h
  rw [List.isEmpty_iff.mp h]
  exact List.not_mem_nil

/-- A transaction that advances a durable nonce and also changes or initialises any authority or
upgrades a program is never allowed, under every policy. Such a transaction could be signed now
and landed much later. -/
theorem durable_nonce_with_admin_blocked (p : FirewallPolicy) (tx : DecodedTx)
    (hNonce : ∃ ix ∈ tx.instructions, ix.kind = .advanceNonce)
    (hAdmin : ∃ ix ∈ tx.instructions,
      ix.kind ∈ authorityChangeKinds ∨ ix.kind ∈ authorityInitKinds ∨ ix.kind = .programUpgrade) :
    evalFirewall p tx = false := by
  apply blocked_of_mem (r := Rule.nonceWithAdmin)
  obtain ⟨ix, hm, hk⟩ := hAdmin
  have hAd : isAuthorityChange ix.kind = true ∨ isAuthorityInit ix.kind = true ∨
      isProgramUpgrade ix.kind = true := by
    simp only [authorityChangeKinds, authorityInitKinds, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    rcases hk with hk | hk | hk <;> (repeat' rcases hk with hk | hk) <;> rw [hk] <;> decide
  unfold violations
  simp only [List.mem_append]
  left; left; left; left; left; left; left; left; left; left; left; left; left
  split
  · exact List.mem_singleton_self _
  · rename_i hc; exact absurd ⟨hNonce, ⟨ix, hm, hAd⟩⟩ hc

/-- An instruction from a recognised program with an unrecognised or malformed discriminant is
never allowed, under every policy (fail closed). -/
theorem unknown_discriminant_blocked (p : FirewallPolicy) (tx : DecodedTx) (ix : ClassifiedIx)
    (hMem : ix ∈ tx.instructions) (hUnk : ix.kind = .unknownDiscriminant) :
    evalFirewall p tx = false := by
  apply blocked_of_mem (r := Rule.unknownDiscriminant)
  unfold violations
  simp only [List.mem_append]
  left; left; left; left; left; left; left; left; left; left; left; left; right
  split
  · exact List.mem_singleton_self _
  · rename_i hc; exact absurd ⟨ix, hMem, hUnk⟩ hc

/-- With the allowlist on, one top-level call to an unlisted program blocks the transaction. -/
theorem unlisted_program_blocked (p : FirewallPolicy) (tx : DecodedTx) (ix : ClassifiedIx)
    (hPol : p.enforceAllowlist = true) (hMem : ix ∈ tx.instructions)
    (hOut : ix.programId ∉ p.allowedPrograms) :
    evalFirewall p tx = false := by
  apply blocked_of_mem (r := Rule.programNotAllowed)
  unfold violations
  simp only [List.mem_append]
  left; left; left; left; left; left; left; left; right
  split
  · exact List.mem_singleton_self _
  · rename_i hc; exact absurd ⟨hPol, ix, hMem, hOut⟩ hc

/-- With the matching policy flag on, every authority replacement (including Assign,
AllocateWithSeed and lockup changes) and every authority initialisation blocks. -/
theorem authority_operations_blocked (p : FirewallPolicy) (tx : DecodedTx) (ix : ClassifiedIx)
    (hMem : ix ∈ tx.instructions)
    (hOp : (p.blockAuthorityChanges = true ∧ ix.kind ∈ authorityChangeKinds) ∨
      (p.blockAuthorityInit = true ∧ ix.kind ∈ authorityInitKinds)) :
    evalFirewall p tx = false := by
  rcases hOp with ⟨hPol, hk⟩ | ⟨hPol, hk⟩
  · apply blocked_of_mem (r := Rule.authorityChange)
    have hA : isAuthorityChange ix.kind = true := by
      simp only [authorityChangeKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
      (repeat' rcases hk with hk | hk) <;> rw [hk] <;> decide
    unfold violations
    simp only [List.mem_append]
    left; left; left; left; left; left; left; right
    split
    · exact List.mem_singleton_self _
    · rename_i hc; exact absurd ⟨hPol, ix, hMem, hA⟩ hc
  · apply blocked_of_mem (r := Rule.authorityInit)
    have hI : isAuthorityInit ix.kind = true := by
      simp only [authorityInitKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
      (repeat' rcases hk with hk | hk) <;> rw [hk] <;> decide
    unfold violations
    simp only [List.mem_append]
    left; left; left; left; left; left; right
    split
    · exact List.mem_singleton_self _
    · rename_i hc; exact absurd ⟨hPol, ix, hMem, hI⟩ hc

/-- An allowed transaction debits at most the cap from the tracked accounts in total, and the
signer keeps at least the rent floor (never below 890,880 lamports) of its supplied balance.
With no balance supplied, an allowed transaction debits nothing from the signer. -/
theorem allowed_outflow_within_cap (p : FirewallPolicy) (tx : DecodedTx)
    (hOk : evalFirewall p tx = true) :
    ownedOutflow tx ≤ p.maxOutflowLamports ∧
    (∀ b, tx.signerBalance = some b →
      signerOutflow tx + rentExemptMinLamports ≤ b ∧ signerOutflow tx + p.minRentFloorLamports ≤ b) ∧
    (tx.signerBalance = none → signerOutflow tx = 0) := by
  have hCap := not_mem_of_allowed hOk Rule.outflowCap
  have hRent := not_mem_of_allowed hOk Rule.rentFloor
  unfold violations at hCap hRent
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, reduceCtorEq,
    and_false, false_or, or_false, and_true, Decidable.not_not] at hCap hRent
  refine ⟨Nat.le_of_not_lt hCap, ?_, ?_⟩
  · intro b hb
    have := hRent
    unfold rentOk at this
    rw [hb] at this
    unfold rentFloor at this
    omega
  · intro hb
    have := hRent
    unfold rentOk at this
    rw [hb] at this
    exact this

private theorem le_outflow_of_mem (accts : List String) (ixs : List ClassifiedIx) (ix : ClassifiedIx)
    (hMem : ix ∈ ixs) : debitFrom accts ix ≤ outflowFrom accts ixs := by
  induction ixs with
  | nil => cases hMem
  | cons y ys ih =>
    unfold outflowFrom at *
    simp only [List.map_cons, List.sum_cons]
    cases hMem with
    | head => omega
    | tail _ h => have := ih h; omega

/-- Every lamport-debiting kind (transfers, every CreateAccount variant, nonce and stake
withdrawals, stake merges and moves, loader deploy, extend and close, native token transfers,
token closes and sweeps, Token-2022 reallocation and native-mint creation) whose source or
authority is tracked has a known amount within the cap in any allowed transaction. This holds
whether or not closes are permitted. -/
theorem allowed_debit_within_cap (p : FirewallPolicy) (tx : DecodedTx) (ix : ClassifiedIx)
    (hOk : evalFirewall p tx = true) (hMem : ix ∈ tx.instructions)
    (hKind : ix.kind ∈ debitKinds)
    (hTracked : (∃ s, ix.source = some s ∧ s ∈ trackedAccounts tx) ∨
      ∃ c ∈ ix.controllers, c ∈ trackedAccounts tx) :
    ∃ n, ix.lamports = some n ∧ n ≤ p.maxOutflowLamports := by
  have hDebit : isDebit ix.kind = true := by
    simp only [debitKinds, List.mem_cons, List.not_mem_nil, or_false] at hKind
    (repeat' rcases hKind with hKind | hKind) <;> rw [hKind] <;> decide
  have hCounts : counts (trackedAccounts tx) ix := ⟨hDebit, hTracked⟩
  have hQ := not_mem_of_allowed hOk Rule.unquantifiedDebit
  unfold violations at hQ
  simp only [List.mem_append, List.mem_ite_nil_right, List.mem_singleton, reduceCtorEq,
    and_false, false_or, or_false, and_true, not_exists, not_and] at hQ
  have hCap := (allowed_outflow_within_cap p tx hOk).1
  cases hl : ix.lamports with
  | none => exact absurd hl (hQ ix hMem hCounts)
  | some n =>
    refine ⟨n, rfl, ?_⟩
    have hLe := le_outflow_of_mem (trackedAccounts tx) tx.instructions ix hMem
    have hEq : debitFrom (trackedAccounts tx) ix = n := by
      unfold debitFrom; simp [hCounts, hl]
    unfold ownedOutflow at hCap
    omega

private theorem eval_true_iff (p : FirewallPolicy) (tx : DecodedTx) :
    evalFirewall p tx = true ↔
      ¬ ((∃ ix ∈ tx.instructions, ix.kind = .advanceNonce) ∧
          (∃ ix ∈ tx.instructions, isAuthorityChange ix.kind = true ∨
            isAuthorityInit ix.kind = true ∨ isProgramUpgrade ix.kind = true)) ∧
      ¬ (∃ ix ∈ tx.instructions, ix.kind = .unknownDiscriminant) ∧
      ¬ (p.blockUnresolvedAlt = true ∧ tx.altResolved = false) ∧
      ¬ (∃ ix ∈ tx.instructions, isDebit ix.kind = true ∧ (ix.source = none ∨ ix.unresolved = true)) ∧
      ¬ (∃ ix ∈ tx.instructions, counts (trackedAccounts tx) ix ∧ ix.lamports = none) ∧
      ¬ (p.enforceAllowlist = true ∧ ∃ ix ∈ tx.instructions, ix.programId ∉ p.allowedPrograms) ∧
      ¬ (p.blockAuthorityChanges = true ∧ ∃ ix ∈ tx.instructions, isAuthorityChange ix.kind = true) ∧
      ¬ (p.blockAuthorityInit = true ∧ ∃ ix ∈ tx.instructions, isAuthorityInit ix.kind = true) ∧
      ¬ (p.blockProgramUpgrades = true ∧ ∃ ix ∈ tx.instructions, isProgramUpgrade ix.kind = true) ∧
      ¬ (p.blockCloseAccount = true ∧ ∃ ix ∈ tx.instructions, isCloseOrSweep ix.kind = true) ∧
      ¬ (p.blockTokenApprovals = true ∧ ∃ ix ∈ tx.instructions, ix.kind = .tokenApprove) ∧
      ¬ (p.blockTokenBurns = true ∧ ∃ ix ∈ tx.instructions, ix.kind = .tokenBurn) ∧
      ¬ (p.maxOutflowLamports < ownedOutflow tx) ∧
      rentOk p tx := by
  unfold evalFirewall violations
  simp only [List.isEmpty_iff, List.append_eq_nil_iff, ite_eq_right_iff, reduceCtorEq, imp_false,
    Decidable.not_not, and_assoc]

private theorem sum_sublist (f : ClassifiedIx → Nat) {l₁ l₂ : List ClassifiedIx}
    (h : l₁.Sublist l₂) : (l₁.map f).sum ≤ (l₂.map f).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- Monotonicity: if a transaction is allowed, so is every transaction made from a subset of
its instructions in the same order. Equivalently, adding instructions anywhere can never turn
a blocked transaction into an allowed one. -/
theorem adding_instructions_never_unblocks (p : FirewallPolicy) (tx : DecodedTx)
    (ixs : List ClassifiedIx) (hSub : ixs.Sublist tx.instructions)
    (hOk : evalFirewall p tx = true) :
    evalFirewall p { tx with instructions := ixs } = true := by
  have h := (eval_true_iff p tx).mp hOk
  have sub : ∀ {P : ClassifiedIx → Prop}, (∃ ix ∈ ixs, P ix) → ∃ ix ∈ tx.instructions, P ix :=
    fun ⟨ix, hm, hp⟩ => ⟨ix, hSub.subset hm, hp⟩
  have hOwned : outflowFrom (trackedAccounts tx) ixs ≤ ownedOutflow tx :=
    sum_sublist _ hSub
  have hSigner : (ixs.map (signerDebit tx.signer)).sum ≤ signerOutflow tx := sum_sublist _ hSub
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  refine (eval_true_iff p _).mpr ⟨?_, ?_, h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun ⟨a, b⟩ => h1 ⟨sub a, sub b⟩
  · exact fun c => h2 (sub c)
  · exact fun c => h4 (sub c)
  · exact fun c => h5 (sub c)
  · exact fun ⟨a, c⟩ => h6 ⟨a, sub c⟩
  · exact fun ⟨a, c⟩ => h7 ⟨a, sub c⟩
  · exact fun ⟨a, c⟩ => h8 ⟨a, sub c⟩
  · exact fun ⟨a, c⟩ => h9 ⟨a, sub c⟩
  · exact fun ⟨a, c⟩ => h10 ⟨a, sub c⟩
  · exact fun ⟨a, c⟩ => h11 ⟨a, sub c⟩
  · exact fun ⟨a, c⟩ => h12 ⟨a, sub c⟩
  · show ¬ (p.maxOutflowLamports < outflowFrom (trackedAccounts tx) ixs)
    simp only [ownedOutflow] at h13 hOwned
    omega
  · show rentOk p { tx with instructions := ixs }
    unfold rentOk signerOutflow at *
    cases hb : tx.signerBalance with
    | none => simp only [hb] at h14 ⊢; omega
    | some b => simp only [hb] at h14 ⊢; omega

end AgentGuard.Firewall
