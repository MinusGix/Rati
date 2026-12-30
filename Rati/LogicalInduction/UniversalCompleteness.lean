/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalInterval
import Rati.LogicalInduction.UniversalExtension

/-!
# A market characterization of order completeness

One-claim markets on nested closed intervals already distinguish complete
Archimedean ordered fields from incomplete ones. Given a nonempty bounded
set of prices, the midpoint of interval n is a near maximum with error much
smaller than the interval's radius. Price changes are summable even when
measured in units of the shrinking interval. Every safe constant quote
would be a least upper bound of the given set.
-/

namespace Rati.LogicalInduction.Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- Set the interval radius to `2⁻ⁿ` and approximate the missing price
to within `2⁻²ⁿ⁻¹`. All estimates stay in the price field. -/
theorem realize_cut {S : Set R} (live : S.Nonempty) (cap : BddAbove S) :
    ∃ a : Bands R, IsLogicalInductorStream a.worlds payoff Set.univ a.market ∧
      ∀ w ∈ a.worlds.limit, IsLUB S w := by
  let r (n : ℕ) := (1/2 : R)^n
  let e (n : ℕ) := r n * (1/2 : R)^(n+1)
  have rp (n) : 0 < r n := by unfold r; positivity
  have ep (n) : 0 < e n := by unfold e; exact mul_pos (rp n) (by positivity)
  have rh (n) : r (n+1) = r n / 2 := by unfold r; rw [pow_succ]; ring
  have eh (n) : e (n+1) = e n / 4 := by unfold e; rw [rh, pow_succ]; ring
  have small (n) : e n ≤ r n / 2 := by
    have le : (1/2 : R)^(n+1) ≤ 1/2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    unfold e
    exact (mul_le_mul_of_nonneg_left le (rp n).le).trans_eq (by ring)
  choose c mem close using fun n => near_max live cap (ep n)
  have move (n) : |c (n+1) - c n| ≤ e n := by
    apply abs_le.mpr
    have h := close (n+1) (c n) (mem n)
    rw [eh] at h
    constructor
    · linarith [ep n]
    · linarith [close n _ (mem (n+1))]
  let a : Bands R :=
    ⟨c, r, fun n => (rp n).le, fun n => by linarith [move n, small n, rh n]⟩
  refine ⟨a, a.safe_of_geometric ?_, ?_⟩
  · intro n
    apply (move n).trans
    change e n ≤ 2 * r n * (1/2 : R)^(n+1)
    rw [mul_assoc]
    exact le_mul_of_one_le_left (ep n).le (by norm_num)
  intro w hw
  have near (n) : -r n ≤ w - c n ∧ w - c n ≤ r n :=
    abs_le.mp (a.worlds.limit_subset n hw)
  constructor
  · intro x hx
    by_contra! lt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.mpr lt))
      (show (1/2 : R) < 1 by norm_num)
    change r n < (x-w)/2 at hn
    linarith [close n x hx, small n, (near n).1, rp n]
  · intro y hy
    by_contra! lt
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr lt)
      (show (1/2 : R) < 1 by norm_num)
    change r n < w-y at hn
    linarith [hy (mem n), (near n).2]

/-- Constant replacement for this very small class of markets already
implies the least-upper-bound property. The reverse implication holds for
arbitrary shrinking evidence streams and claim types by `constant_replacement`. -/
theorem replacement_iff_complete :
    (∀ a : Bands R, IsLogicalInductorStream a.worlds payoff Set.univ a.market →
      ∃ p, IsLogicalInductorStream a.worlds payoff Set.univ (fun _ => p)) ↔
      HasSuprema R := by
  constructor
  · intro replace S live cap
    obtain ⟨a, safe, unique⟩ := realize_cut live cap
    obtain ⟨p, fixed⟩ := replace a safe
    exact ⟨_, unique _ (a.limit_of_fixed fixed)⟩
  intro lub a safe
  exact (constant_replacement lub).mp ⟨a.market, safe⟩

/-- An explicit input for every failure of completeness, with no possible
world surviving all dates. -/
theorem moving_only {S : Set R} (live : S.Nonempty) (cap : BddAbove S)
    (gap : ∀ w, ¬ IsLUB S w) :
    ∃ a : Bands R, a.worlds.limit = ∅ ∧
      IsLogicalInductorStream a.worlds payoff Set.univ a.market ∧
      ∀ p, ¬ IsLogicalInductorStream a.worlds payoff Set.univ (fun _ => p) := by
  obtain ⟨a, safe, top⟩ := realize_cut live cap
  have no (w) (hw : w ∈ a.worlds.limit) : False := gap w (top w hw)
  exact ⟨a, Set.eq_empty_of_forall_notMem no, safe,
    fun _ fixed => no _ (a.limit_of_fixed fixed)⟩

end Rati.LogicalInduction.Universal.Interval
