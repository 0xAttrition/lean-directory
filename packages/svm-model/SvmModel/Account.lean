namespace SvmModel.Account

/-- Solana public key modeled as a natural-number identifier. -/
abbrev Pubkey := Nat

/-- Fixed storage overhead per Solana account in bytes (Agave `ACCOUNT_STORAGE_OVERHEAD`). -/
def accountOverheadBytes : Nat := 128

/-- Solana mainnet rent rate in lamports per byte-year (`DEFAULT_LAMPORTS_PER_BYTE_YEAR`). -/
def lamportsPerByteYear : Nat := 3480

/-- Solana mainnet rent-exemption threshold in years (`DEFAULT_EXEMPTION_THRESHOLD`). -/
def exemptionThresholdYears : Nat := 2

/-- Formal model of a Solana Virtual Machine (SVM) account and its transaction-level flags. -/
structure SvmAccount where
  pubkey : Nat
  owner : Nat
  lamports : Nat
  dataLen : Nat
  dataHash : Nat
  executable : Bool
  isSigner : Bool
  isWritable : Bool
  deriving Repr, DecidableEq

/-- Privilege metadata passed for an account across a Cross-Program Invocation (CPI). -/
structure AccountMeta where
  pubkey : Nat
  isSigner : Bool
  isWritable : Bool
  deriving Repr, DecidableEq

/-- Extract CPI privilege metadata from an SVM account. -/
def toMeta (acct : SvmAccount) : AccountMeta :=
  { pubkey := acct.pubkey, isSigner := acct.isSigner, isWritable := acct.isWritable }

/-- Exact Solana mainnet rent-exempt minimum balance in lamports for an account of `dataLen` bytes. -/
def rentExemptMinimum (dataLen : Nat) : Nat :=
  (128 + dataLen) * 6960

/-- True when an account holds at least its rent-exempt minimum lamport balance. -/
def isRentExempt (acct : SvmAccount) : Bool :=
  acct.lamports >= rentExemptMinimum acct.dataLen

/-- True when `callerProgram` satisfies the SVM preconditions to mutate `acct`. -/
def canModify (acct : SvmAccount) (callerProgram : Nat) : Bool :=
  acct.owner == callerProgram && acct.isWritable && !acct.executable

/-- Sum of lamports across a list of SVM accounts. -/
def totalLamports : List SvmAccount → Nat
  | [] => 0
  | a :: rest => a.lamports + totalLamports rest

/-- A 0-byte account requires exactly 890,880 lamports for rent exemption on Solana mainnet. -/
theorem rent_exempt_zero_bytes_exact :
    rentExemptMinimum 0 = 890880 := rfl

/-- An 82-byte SPL Token Mint account requires exactly 1,461,600 lamports for rent exemption. -/
theorem rent_exempt_spl_mint_exact :
    rentExemptMinimum 82 = 1461600 := rfl

/-- A 165-byte SPL Token Account requires exactly 2,039,280 lamports for rent exemption. -/
theorem rent_exempt_spl_token_account_exact :
    rentExemptMinimum 165 = 2039280 := rfl

/-- Rent-exempt minimum balance is monotonically non-decreasing in account data length. -/
theorem rent_exempt_monotonic (a b : Nat) (h : a ≤ b) :
    rentExemptMinimum a ≤ rentExemptMinimum b := by
  unfold rentExemptMinimum
  omega

/-- Every account has a strictly positive rent-exempt minimum balance due to the 128-byte overhead. -/
theorem rent_exempt_positive (dataLen : Nat) :
    0 < rentExemptMinimum dataLen := by
  unfold rentExemptMinimum
  omega

end SvmModel.Account
