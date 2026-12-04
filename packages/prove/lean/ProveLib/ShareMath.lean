/- Spec family `share-math`: `ShareMath.deposit` and `ShareMath.redeem`.
Rust shape: a struct with fields `total_assets, total_shares, v_assets, v_shares: u64`, taken by value or
`&`; deposit/redeem return `(Vault, u64)`. Any error type. -/
import ProveLib.Common
import ShareMath.Conversion
open Aeneas Aeneas.Std Aeneas.Std.WP Result

set_option hygiene false in
/-- `deposit(v, assets)` refines `ShareMath.deposit`: never panics, `Ok (w, shares)` is exactly the spec
result, and `Err` happens only when the spec rejects, the checked `u128` share computation
(`ShareMath.mulDivFloorChecked`) overflows, or a new total does not fit in `u64`. -/
macro "refines_share_math_deposit" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ v assets, $f v assets ⦃ r => match r with
      | .Ok (w, shares) => ShareMath.deposit
            ⟨v.total_assets.val, v.total_shares.val, v.v_assets.val, v.v_shares.val⟩ assets.val =
          some (⟨w.total_assets.val, w.total_shares.val, w.v_assets.val, w.v_shares.val⟩, shares.val)
      | .Err _ => ∀ n minted, ShareMath.deposit
            ⟨v.total_assets.val, v.total_shares.val, v.v_assets.val, v.v_shares.val⟩ assets.val = some (n, minted) →
          ShareMath.mulDivFloorChecked assets.val (v.total_shares.val + v.v_shares.val)
            (v.total_assets.val + v.v_assets.val) = none ∨ U64.max < n.totalAssets ∨ U64.max < n.totalShares ⦄ := $pf)

set_option hygiene false in
/-- `redeem(v, shares)` refines `ShareMath.redeem`: never panics, `Ok (w, assets)` is exactly the spec
result, and `Err` happens only when the spec rejects or the checked `u128` payout computation
(`ShareMath.mulDivFloorChecked`) fails (zero divisor, overflow, or a result above `u64::MAX`). -/
macro "refines_share_math_redeem" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ v shares, $f v shares ⦃ r => match r with
      | .Ok (w, assets) => ShareMath.redeem
            ⟨v.total_assets.val, v.total_shares.val, v.v_assets.val, v.v_shares.val⟩ shares.val =
          some (⟨w.total_assets.val, w.total_shares.val, w.v_assets.val, w.v_shares.val⟩, assets.val)
      | .Err _ => ShareMath.redeem
            ⟨v.total_assets.val, v.total_shares.val, v.v_assets.val, v.v_shares.val⟩ shares.val = none ∨
          ShareMath.mulDivFloorChecked shares.val (v.total_assets.val + v.v_assets.val)
            (v.total_shares.val + v.v_shares.val) = none ⦄ := $pf)

/-- Redeeming more shares than exist is rejected by the spec. -/
theorem ProveLib.redeem_none_of_lt (v : ShareMath.Vault) (s : Nat) (h : v.totalShares < s) :
    ShareMath.redeem v s = none := by
  unfold ShareMath.redeem
  rw [if_neg (by omega)]

syntax "prove_share_math" "[" ident,* "]" "[" ident,* "]" : tactic

/- Family script: the generic script, then the floor-division fact the zero-share and payout branches
need (`0 < p / d` when `0 < d ≤ p`, for both conversion directions) added just before the final
arithmetic, where `simp_all` can no longer erase it. -/
open Lean in
macro_rules
  | `(tactic| prove_share_math [$defs,*] [$specs,*]) => do
    let lem (d : TSyntax `ident) : TSyntax ``Lean.Parser.Tactic.simpLemma :=
      ⟨mkNode ``Lean.Parser.Tactic.simpLemma #[mkNullNode, mkNullNode, d.raw]⟩
    let ds := defs.getElems.map lem
    let ss := specs.getElems.map lem
    `(tactic| (
      intro v x
      simp only [$ds,*, core.option.Option.ok_or, global_simps]
      step*
      iterate 6 all_goals (try (split <;> try step*))
      all_goals (try step*)
      iterate 2 all_goals (try (split <;> try step*))
      all_goals (try simp_all [$ss,*])
      all_goals (try split_ifs)
      all_goals (try simp_all [$ss,*])
      all_goals (try simp only [ite_eq_right_iff, reduceCtorEq, imp_false])
      all_goals (
        have _hd : v.total_assets.val + v.v_assets.val ≤ x.val * (v.total_shares.val + v.v_shares.val) →
            0 < v.total_assets.val + v.v_assets.val →
            0 < x.val * (v.total_shares.val + v.v_shares.val) / (v.total_assets.val + v.v_assets.val) := Nat.div_pos
        have _hr : v.total_shares.val + v.v_shares.val ≤ x.val * (v.total_assets.val + v.v_assets.val) →
            0 < v.total_shares.val + v.v_shares.val →
            0 < x.val * (v.total_assets.val + v.v_assets.val) / (v.total_shares.val + v.v_shares.val) := Nat.div_pos
        intros
        -- scalar_tac last, so a failure reports the arithmetic goal of the broken clause.
        first | (apply decide_eq_false; scalar_tac) | (left; exact ProveLib.redeem_none_of_lt ⟨v.total_assets.val, v.total_shares.val, v.v_assets.val, v.v_shares.val⟩ x.val (by omega)) | scalar_tac)))
