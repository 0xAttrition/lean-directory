namespace AgentGuard.Slippage

/-- Absolute difference between two natural numbers (scaled integer prices). -/
def absDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

/-- Dual-source slippage invariant: pool price is non-zero and deviation is within `maxBps` basis points. -/
def withinSlippage (quotedPrice poolPrice maxBps : Nat) : Prop :=
  poolPrice > 0 ∧ absDiff quotedPrice poolPrice * 10000 ≤ poolPrice * maxBps

/-- Executable boolean guard checking dual-source price slippage in integer basis points. -/
def checkSlippageBps (quotedPrice poolPrice maxBps : Nat) : Bool :=
  decide (poolPrice > 0) && decide (absDiff quotedPrice poolPrice * 10000 ≤ poolPrice * maxBps)

theorem abs_diff_self (a : Nat) : absDiff a a = 0 := by
  unfold absDiff
  split <;> omega

theorem abs_diff_symm (a b : Nat) : absDiff a b = absDiff b a := by
  unfold absDiff
  split <;> split <;> omega

theorem slippage_equal_prices_accepted (poolPrice maxBps : Nat) (hPos : poolPrice > 0) :
    withinSlippage poolPrice poolPrice maxBps := by
  refine ⟨hPos, ?_⟩
  rw [abs_diff_self]
  simp

theorem slippage_guard_sound (quotedPrice poolPrice maxBps : Nat) :
    checkSlippageBps quotedPrice poolPrice maxBps = true ↔
      withinSlippage quotedPrice poolPrice maxBps := by
  unfold checkSlippageBps withinSlippage
  simp

theorem slippage_guard_rejects_excess (quotedPrice poolPrice maxBps : Nat)
    (hExcess : absDiff quotedPrice poolPrice * 10000 > poolPrice * maxBps) :
    checkSlippageBps quotedPrice poolPrice maxBps = false := by
  unfold checkSlippageBps
  have hNot : ¬ (absDiff quotedPrice poolPrice * 10000 ≤ poolPrice * maxBps) := by omega
  simp [hNot]

theorem slippage_guard_rejects_zero_pool (quotedPrice maxBps : Nat) :
    checkSlippageBps quotedPrice 0 maxBps = false := by
  simp [checkSlippageBps]

end AgentGuard.Slippage
