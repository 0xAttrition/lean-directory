namespace AgentGuard.Lease

/-- Crash-safe execution lease stored in D1 or on-chain state. -/
structure LeaseState where
  holder : Nat
  leaseUntil : Nat
  deriving Repr, DecidableEq

/-- A worker can acquire the lease at timestamp `now` only once the previous lease has expired. -/
def canAcquireLease (now leaseUntil : Nat) : Prop :=
  now ≥ leaseUntil

instance (now leaseUntil : Nat) : Decidable (canAcquireLease now leaseUntil) :=
  inferInstanceAs (Decidable (now ≥ leaseUntil))

/-- Acquire a fresh lease starting at `now` for `duration` seconds. -/
def acquireLease (holder now duration : Nat) : LeaseState :=
  { holder := holder, leaseUntil := now + duration }

/-- Append-only ledger of settled payout intent nonces. -/
structure PayoutLedger where
  settledNonces : List Nat
  deriving Repr, DecidableEq

/-- An intent nonce can be settled only if it has not been recorded yet. -/
def canSettleIntent (ledger : PayoutLedger) (nonce : Nat) : Prop :=
  nonce ∉ ledger.settledNonces

/-- Commit an intent nonce to the ledger before signing/broadcasting the transaction. -/
def recordIntent (ledger : PayoutLedger) (nonce : Nat) : PayoutLedger :=
  { settledNonces := nonce :: ledger.settledNonces }

theorem lease_lock_monotonic (holder now oldLeaseUntil duration : Nat)
    (hCan : canAcquireLease now oldLeaseUntil) (hDur : duration > 0) :
    (acquireLease holder now duration).leaseUntil > oldLeaseUntil := by
  unfold canAcquireLease at hCan
  unfold acquireLease
  dsimp
  omega

theorem lease_prevents_concurrent_acquire (holder now duration t : Nat)
    (hWindow : t < (acquireLease holder now duration).leaseUntil) :
    ¬ canAcquireLease t (acquireLease holder now duration).leaseUntil := by
  unfold canAcquireLease acquireLease at *
  dsimp at *
  omega

theorem lease_reacquirable_after_expiry (holder now duration t : Nat)
    (hAfter : t ≥ (acquireLease holder now duration).leaseUntil) :
    canAcquireLease t (acquireLease holder now duration).leaseUntil := by
  exact hAfter

theorem intent_before_sign_unique (ledger : PayoutLedger) (nonce : Nat) :
    ¬ canSettleIntent (recordIntent ledger nonce) nonce := by
  unfold canSettleIntent recordIntent
  intro hNotMem
  apply hNotMem
  simp

theorem intent_settle_preserves_settled (ledger : PayoutLedger) (nonce prev : Nat)
    (hPrev : prev ∈ ledger.settledNonces) :
    ¬ canSettleIntent (recordIntent ledger nonce) prev := by
  unfold canSettleIntent recordIntent
  intro hNotMem
  apply hNotMem
  exact List.mem_cons_of_mem nonce hPrev

end AgentGuard.Lease
