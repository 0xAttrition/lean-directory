namespace AgentGuard.MoneyMath

/-- Floor integer share of `pool` lamports for a recipient with weight `weight` out of `totalWeight`. -/
def floorShare (pool weight totalWeight : Nat) : Nat :=
  (pool * weight) / totalWeight

/-- Compute floor lamport payouts across a list of recipient weights. -/
def floorPayouts (pool : Nat) (weights : List Nat) (totalWeight : Nat) : List Nat :=
  weights.map (fun w => floorShare pool w totalWeight)

/-- Total sum of a list of natural numbers (lamports or weights). -/
def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

/-- Undistributed floor-rounding carry (dust) kept in the vault pool. -/
def carryLamports (pool : Nat) (weights : List Nat) (totalWeight : Nat) : Nat :=
  pool - sumList (floorPayouts pool weights totalWeight)

/-- Basis-point fee calculation using integer floor division (10000 bps = 100%). -/
def bpsFee (amount bps : Nat) : Nat :=
  (amount * bps) / 10000

/-- Net payout after deducting a basis-point fee. -/
def bpsNet (amount bps : Nat) : Nat :=
  amount - bpsFee amount bps

/-- Remaining lamport balance after withdrawing `amount`. -/
def withdrawLamports (balance amount : Nat) : Nat :=
  balance - amount

theorem floor_share_mul_le (pool weight totalWeight : Nat) (_ : totalWeight > 0) :
    floorShare pool weight totalWeight * totalWeight ≤ pool * weight := by
  unfold floorShare
  have h := Nat.div_mul_le_self (pool * weight) totalWeight
  exact h

theorem floor_share_le_pool (pool weight totalWeight : Nat)
    (_ : totalWeight > 0) (hWeight : weight ≤ totalWeight) :
    floorShare pool weight totalWeight ≤ pool := by
  unfold floorShare
  apply Nat.div_le_of_le_mul
  have hMul : pool * weight ≤ pool * totalWeight := Nat.mul_le_mul_left pool hWeight
  simpa [Nat.mul_comm] using hMul

theorem sum_floor_shares_mul_le (pool totalWeight : Nat) (weights : List Nat)
    (hTot : totalWeight > 0) :
    sumList (floorPayouts pool weights totalWeight) * totalWeight ≤ pool * sumList weights := by
  induction weights with
  | nil =>
      simp [floorPayouts, sumList]
  | cons w ws ih =>
      simp only [floorPayouts, List.map_cons, sumList]
      rw [Nat.add_mul, Nat.mul_add]
      have hHead : floorShare pool w totalWeight * totalWeight ≤ pool * w :=
        floor_share_mul_le pool w totalWeight hTot
      exact Nat.add_le_add hHead ih

theorem sum_floor_shares_le_pool (pool totalWeight : Nat) (weights : List Nat)
    (hTot : totalWeight > 0) (hSum : sumList weights ≤ totalWeight) :
    sumList (floorPayouts pool weights totalWeight) ≤ pool := by
  have h1 : sumList (floorPayouts pool weights totalWeight) * totalWeight ≤ pool * sumList weights :=
    sum_floor_shares_mul_le pool totalWeight weights hTot
  have h2 : pool * sumList weights ≤ pool * totalWeight :=
    Nat.mul_le_mul_left pool hSum
  have h3 : sumList (floorPayouts pool weights totalWeight) * totalWeight ≤ pool * totalWeight :=
    Nat.le_trans h1 h2
  exact Nat.le_of_mul_le_mul_right h3 hTot

theorem lamport_split_conserved (pool totalWeight : Nat) (weights : List Nat)
    (hTot : totalWeight > 0) (hSum : sumList weights ≤ totalWeight) :
    sumList (floorPayouts pool weights totalWeight) + carryLamports pool weights totalWeight = pool := by
  unfold carryLamports
  have hLe := sum_floor_shares_le_pool pool totalWeight weights hTot hSum
  omega

theorem carry_bounded_by_pool (pool totalWeight : Nat) (weights : List Nat) :
    carryLamports pool weights totalWeight ≤ pool := by
  unfold carryLamports
  exact Nat.sub_le pool _

theorem bps_fee_bounded (amount bps : Nat) (hBps : bps ≤ 10000) :
    bpsFee amount bps ≤ amount := by
  unfold bpsFee
  have hMul : amount * bps ≤ amount * 10000 := Nat.mul_le_mul_left amount hBps
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hMul)

theorem bps_fee_plus_net (amount bps : Nat) (hBps : bps ≤ 10000) :
    bpsFee amount bps + bpsNet amount bps = amount := by
  unfold bpsNet
  have hLe := bps_fee_bounded amount bps hBps
  omega

theorem bps_fee_zero (amount : Nat) :
    bpsFee amount 0 = 0 := by
  simp [bpsFee]

theorem bps_fee_full (amount : Nat) :
    bpsFee amount 10000 = amount := by
  unfold bpsFee
  exact Nat.mul_div_cancel amount (by decide : 10000 > 0)

theorem reserve_floor_preserved (balance reserve amount : Nat)
    (hGuard : balance ≥ reserve + amount) :
    withdrawLamports balance amount ≥ reserve := by
  unfold withdrawLamports
  omega

theorem reserve_withdrawal_conserved (balance reserve amount : Nat)
    (hGuard : balance ≥ reserve + amount) :
    withdrawLamports balance amount + amount = balance := by
  unfold withdrawLamports
  omega

end AgentGuard.MoneyMath
