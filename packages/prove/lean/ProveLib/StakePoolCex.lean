/- Counterexample search for the `stake-pool` family. Never part of a proof: `prove` runs it only after
every verdict is final, on a second `-all-computable` translation, and only prints what it finds.

Each `refines_stake_pool_*` statement shape in `ProveLib.StakePool` has one `cex_stake_pool_*` macro here,
taking the same arguments without the proof (`cex_stake_pool_fee_wrapper <field> <name> <fn>`). It defines
`<name> : Nat → Nat → ProveLib.Cex.Out` (budget, seed), which tests the shipped relation on concrete inputs:
the function returns `ok o` with `Option.map (·.val) o` equal to the spec value. A panic or divergence is a
counterexample too, since every statement says the function never panics. `counterexample.test.mjs` checks
that each spec expression here matches its statement macro.

Inputs: the full product of generic boundary pools when there are at most three arguments, then seeded
random draws (half from the pool, a quarter below min(1000, MAX + 1), a quarter over the full range) up to `budget`.
The pools are generic (0, small primes, powers of two and ten, MAX - 1, MAX), not tuned to any fixture.
A `StakePool` argument sets the fields the statement reads and leaves the other of its nine fields 0.
shortcut: a crate whose `StakePool` has more than these nine fields does not elaborate here, so its search
reports "unavailable"; generate the literal from the crate's Types.lean if real pools need it. -/
import ProveLib.StakePool
import Lean.Data.Json
open Aeneas Aeneas.Std Result

namespace ProveLib.Cex

structure Out where
  found : Bool
  tested : Nat
  input : String := ""
  actual : String := ""
  expected : String := ""

def u64Pool : List Nat := [0, 1, 2, 3, 5, 7, 10, 100, 1000, 2 ^ 32, 2 ^ 63, 2 ^ 64 - 2, 2 ^ 64 - 1]
def u8Pool : List Nat := [0, 1, 2, 3, 5, 7, 10, 100, 127, 128, 254, 255]
/-- An argument's boundary pool and its maximum. -/
def u64Arg : List Nat × Nat := (u64Pool, 2 ^ 64 - 1)
def u8Arg : List Nat × Nat := (u8Pool, 255)

/-- A scalar from a natural number (every value drawn here fits the width). -/
def sc {ty : UScalarTy} (n : Nat) : UScalar ty := ⟨BitVec.ofNat _ n⟩

def errName : Error → String
  | .assertionFailure => "assertionFailure" | .integerOverflow => "integerOverflow"
  | .divisionByZero => "divisionByZero" | .arrayOutOfBounds => "arrayOutOfBounds"
  | .maximumSizeExceeded => "maximumSizeExceeded" | .panic => "panic" | .undef => "undef"

def render {α} (val : α → Nat) (r : Result (Option α)) : String :=
  match r.match with
  | .ok none => "None"
  | .ok (some v) => s!"Some({val v})"
  | .div => "no result (diverges)"
  | .vis (.fail e) _ => s!"panic ({errName e})"

def specStr : Option Nat → String
  | none => "None"
  | some n => s!"Some({n})"

/-- The shipped relation at one input: `ok o` with the values of `o` equal to the spec. Otherwise the
input, what the function did, and what the spec says. -/
def check {α} (val : α → Nat) (r : Result (Option α)) (e : Option Nat) (input : String) :
    Option (String × String × String) :=
  match r.match with
  | .ok o => if o.map val == e then none else some (input, render val r, specStr e)
  | _ => some (input, render val r, specStr e)

/-- SplitMix64. -/
structure Rng where
  s : UInt64

def Rng.next (g : Rng) : UInt64 × Rng :=
  let s := g.s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), ⟨s⟩)

def Rng.draw (g : Rng) (arg : List Nat × Nat) : Nat × Rng :=
  let (a, g) := g.next
  let (b, g) := g.next
  match a.toNat % 4 with
  | 0 | 1 => (arg.1[b.toNat % arg.1.length]!, g)
  | 2 => (b.toNat % (min 1000 (arg.2 + 1)), g)
  | _ => (b.toNat % (arg.2 + 1), g)

def product : List (List Nat) → List (List Nat)
  | [] => [[]]
  | p :: ps => p.flatMap fun x => (product ps).map (x :: ·)

/-- Test `t` on the boundary product (at most three arguments), then on seeded random draws, until it
returns a counterexample or `budget` inputs are tested. -/
def search (budget seed : Nat) (args : List (List Nat × Nat))
    (t : List Nat → Option (String × String × String)) : Out := Id.run do
  let mut tested := 0
  for xs in (if args.length ≤ 3 then product (args.map (·.1)) else []) do
    if tested ≥ budget then break
    tested := tested + 1
    if let some (i, a, e) := t xs then return { found := true, tested, input := i, actual := a, expected := e }
  let mut g : Rng := ⟨seed.toUInt64⟩
  while tested < budget do
    let mut xs : Array Nat := #[]
    for arg in args do
      let (v, g') := g.draw arg
      g := g'
      xs := xs.push v
    tested := tested + 1
    if let some (i, a, e) := t xs.toList then return { found := true, tested, input := i, actual := a, expected := e }
  return { found := false, tested }

/-- One machine-readable line per obligation for the host. -/
def emit (short : String) (o : Out) : IO Unit := do
  let base := [("found", Lean.toJson o.found), ("tested", Lean.toJson o.tested)]
  let more := if o.found then [("input", Lean.toJson o.input), ("actual", Lean.toJson o.actual),
    ("expected", Lean.toJson o.expected)] else []
  IO.println s!"@@CEX@@ {short} {(Lean.Json.mkObj (base ++ more)).compress}"
  (← IO.getStdout).flush

set_option hygiene false in
open Lean in
/-- The nine-field `StakePool` literal with `total`, `supply` and the named fields set, the rest 0. -/
def poolLit (total supply : Term) (set : List (String × Term)) : MacroM Term := do
  let z ← `(ProveLib.Cex.sc 0)
  let zf ← `({ denominator := ProveLib.Cex.sc 0, numerator := ProveLib.Cex.sc 0 })
  let get (n : String) (d : Term) : Term := (set.lookup n).getD d
  `({ total_lamports := $total, pool_token_supply := $supply, epoch_fee := $(get "epoch_fee" zf),
      stake_deposit_fee := $(get "stake_deposit_fee" zf), stake_withdrawal_fee := $(get "stake_withdrawal_fee" zf),
      stake_referral_fee := $(get "stake_referral_fee" z), sol_deposit_fee := $(get "sol_deposit_fee" zf),
      sol_referral_fee := $(get "sol_referral_fee" z), sol_withdrawal_fee := $(get "sol_withdrawal_fee" zf) })

end ProveLib.Cex

set_option hygiene false in
macro "cex_stake_pool_fee_apply" thm:ident f:ident : command => `(
def $thm (budget seed : Nat) : ProveLib.Cex.Out :=
  ProveLib.Cex.search budget seed [ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg] fun xs =>
    let num := xs[0]!; let den := xs[1]!; let amt := xs[2]!
    ProveLib.Cex.check UScalar.val ($f { denominator := ProveLib.Cex.sc den, numerator := ProveLib.Cex.sc num } (ProveLib.Cex.sc amt))
      (some (ShareMath.StakePool.feeApply num den amt)) s!"fee={num}/{den}, amt={amt}")

set_option hygiene false in
macro "cex_stake_pool_deposit" thm:ident f:ident : command => do
  let p ← ProveLib.Cex.poolLit (← `(ProveLib.Cex.sc total)) (← `(ProveLib.Cex.sc supply)) []
  `(def $thm (budget seed : Nat) : ProveLib.Cex.Out :=
    ProveLib.Cex.search budget seed [ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg] fun xs =>
      let total := xs[0]!; let supply := xs[1]!; let x := xs[2]!
      ProveLib.Cex.check UScalar.val ($f $p (ProveLib.Cex.sc x))
        (ShareMath.StakePool.poolTokensForDeposit total supply x)
        s!"pool(total_lamports={total}, pool_token_supply={supply}), lamports={x}")

set_option hygiene false in
macro "cex_stake_pool_withdraw" thm:ident f:ident : command => do
  let p ← ProveLib.Cex.poolLit (← `(ProveLib.Cex.sc total)) (← `(ProveLib.Cex.sc supply)) []
  `(def $thm (budget seed : Nat) : ProveLib.Cex.Out :=
    ProveLib.Cex.search budget seed [ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg] fun xs =>
      let total := xs[0]!; let supply := xs[1]!; let x := xs[2]!
      ProveLib.Cex.check UScalar.val ($f $p (ProveLib.Cex.sc x))
        (ShareMath.StakePool.lamportsWithdrawAmount total supply x)
        s!"pool(total_lamports={total}, pool_token_supply={supply}), pool_tokens={x}")

set_option hygiene false in
macro "cex_stake_pool_referral_fee" fld:ident thm:ident f:ident : command => do
  let fname := fld.getId.toString
  let p ← ProveLib.Cex.poolLit (← `(ProveLib.Cex.sc 0)) (← `(ProveLib.Cex.sc 0)) [(fname, ← `(ProveLib.Cex.sc pct))]
  let lbl : Lean.Term := Lean.quote s!"pool({fname}="
  `(def $thm (budget seed : Nat) : ProveLib.Cex.Out :=
    ProveLib.Cex.search budget seed [ProveLib.Cex.u8Arg, ProveLib.Cex.u64Arg] fun xs =>
      let pct := xs[0]!; let x := xs[1]!
      ProveLib.Cex.check UScalar.val ($f $p (ProveLib.Cex.sc x))
        (ShareMath.StakePool.referralFee pct x) ($lbl ++ s!"{pct}), fee={x}"))

set_option hygiene false in
macro "cex_stake_pool_fee_wrapper" fld:ident thm:ident f:ident : command => do
  let fname := fld.getId.toString
  let fee ← `({ denominator := ProveLib.Cex.sc den, numerator := ProveLib.Cex.sc num })
  let p ← ProveLib.Cex.poolLit (← `(ProveLib.Cex.sc 0)) (← `(ProveLib.Cex.sc 0)) [(fname, fee)]
  let lbl : Lean.Term := Lean.quote s!"pool({fname}="
  `(def $thm (budget seed : Nat) : ProveLib.Cex.Out :=
    ProveLib.Cex.search budget seed [ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg] fun xs =>
      let num := xs[0]!; let den := xs[1]!; let x := xs[2]!
      ProveLib.Cex.check UScalar.val ($f $p (ProveLib.Cex.sc x))
        (ShareMath.StakePool.poolTokensFee num den x) ($lbl ++ s!"{num}/{den}), amount={x}"))

set_option hygiene false in
macro "cex_stake_pool_epoch_fee" thm:ident f:ident : command => do
  let fee ← `({ denominator := ProveLib.Cex.sc den, numerator := ProveLib.Cex.sc num })
  let p ← ProveLib.Cex.poolLit (← `(ProveLib.Cex.sc total)) (← `(ProveLib.Cex.sc supply)) [("epoch_fee", fee)]
  `(def $thm (budget seed : Nat) : ProveLib.Cex.Out :=
    ProveLib.Cex.search budget seed
      [ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg] fun xs =>
      let total := xs[0]!; let supply := xs[1]!; let num := xs[2]!; let den := xs[3]!; let x := xs[4]!
      ProveLib.Cex.check UScalar.val ($f $p (ProveLib.Cex.sc x))
        (ShareMath.StakePool.epochFeeAmount total supply num den x)
        s!"pool(total_lamports={total}, pool_token_supply={supply}, epoch_fee={num}/{den}), reward={x}")

set_option hygiene false in
macro "cex_stake_pool_lamports_per_token" thm:ident f:ident : command => do
  let p ← ProveLib.Cex.poolLit (← `(ProveLib.Cex.sc total)) (← `(ProveLib.Cex.sc supply)) []
  `(def $thm (budget seed : Nat) : ProveLib.Cex.Out :=
    ProveLib.Cex.search budget seed [ProveLib.Cex.u64Arg, ProveLib.Cex.u64Arg] fun xs =>
      let total := xs[0]!; let supply := xs[1]!
      ProveLib.Cex.check UScalar.val ($f $p)
        (ShareMath.StakePool.lamportsPerPoolToken total supply)
        s!"pool(total_lamports={total}, pool_token_supply={supply})")
