/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchPool
import Rati.LogicalInduction.UniversalSettlement

/-!
# The exact worst-case wealth at each prefix

The balance retained through last night times the smaller current
endpoint price is the reciprocal of the least gross wealth cap at
this horizon. This is computable from a finite list of rational quotes.
The pooled price has a reciprocal guarantee at least as large as the
prior average of those of its experts, at *every* horizon.
-/

namespace Rati.LogicalInduction.Branching.Pool

open Universal Universal.Interval Odds Finset

variable {R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {P : Market Unit R} {n : ℕ}
  {E : ι → Rule (Unit → R)} {π s : ι → R} {j : ι} {G : R}
  {p : Unit → R} {D : R}

/-- Two scalar inequalities suffice for every nonnegative affine gamble. -/
theorem centered_iff (pos : 0 < D) :
    Centered ((stream R x).atDay n) payoff p (D - 1) ↔
      ∀ b, 1 ≤ D * frac x n (p ()) b := by
  rw [centered_floor_iff, sub_add_cancel]
  constructor
  · intro h b
    have cover : Carries ((stream R x).atDay n) payoff p (payoff (endpoint R x n b)) (1 / D) := by
      refine ⟨(one_div_pos.mpr pos).le, fun q c low => ?_⟩
      rw [one_div, inv_mul_eq_div, div_le_iff₀' pos]
      exact h _ _ low _ (endpoint_live R x n b)
    have le := (carries_iff_frac.mp cover).2 b
    rwa [payoff, frac_full, mul_one, div_le_iff₀' pos] at le
  intro h q c low w hw
  have cover : Carries ((stream R x).atDay n) payoff p (payoff w) (1 / D) := by
    refine carries_iff_frac.mpr ⟨(one_div_pos.mpr pos).le, fun b => ?_⟩
    rw [payoff, one_div, inv_mul_eq_div, div_le_iff₀' pos]
    refine le_trans ?_ (h b)
    cases b <;> linarith [frac_sum x n w, frac_nn hw true, frac_nn hw false]
  have le := cover.2 _ _ low
  rwa [one_div, inv_mul_eq_div, div_le_iff₀' pos] at le

/-- One endpoint price times the surviving fraction of the initial balance. -/
def standing (x : Path) (P : Market Unit R) (n : ℕ) : R :=
  balance (rates x P) n * min (frac x n (P n ()) false) (frac x n (P n ()) true)

theorem strict (x : Path) (P : Market Unit R) (n : ℕ) (b : Bool) :
    0 < frac x n (repair x P n ()) b := by
  obtain ⟨K, deep⟩ := (tree R x).repair_daily P n
  have nn := BooleanFrontier.centered_nonneg deep ((tree R x).live n)
  have h : Centered ((stream R x).atDay n) payoff (repair x P n) (K+1-1) := by
    rw [add_sub_cancel_right]
    exact deep
  have pos : 0 < K+1 := by positivity
  exact pos_of_mul_pos_right (zero_lt_one.trans_le ((centered_iff pos).mp h b)) pos.le

theorem balance_pos (interior : ∀ i b, 0 < frac x i (P i ()) b)
    (valid : ∀ i, P i () ∈ (stream R x).atDay i) (n : ℕ) :
    0 < balance (rates x P) n := by
  apply prod_pos
  intro i _
  exact lt_min (div_pos (interior i false) (frac_pos_of_later (Nat.lt_succ_self i)
    (valid _) false)) (div_pos (interior i true) (frac_pos_of_later (Nat.lt_succ_self i)
    (valid _) true))

theorem standing_pos (x : Path) (P : Market Unit R) (n : ℕ) :
    0 < standing x (repair x P) n :=
  mul_pos (balance_pos (strict x P) (inside x P) n)
    (lt_min (strict x P n false) (strict x P n true))

theorem standing_le (valid : ∀ i, P i () ∈ (stream R x).atDay i) (n : ℕ) :
    standing x P n ≤ 1 := by
  have h : Rates (stream R x) payoff P (rates x P) := retained_best valid
  have ok : Admissible (stream R x) payoff P :=
    fun i => (respects_iff (radius_pos R i).le).mpr (valid i)
  have lim := (h.funded_zero ok).antitone (Nat.zero_le n)
  rw [balance_zero] at lim
  refine le_trans (mul_le_of_le_one_right (h.nonneg n) ?_) lim
  exact (min_le_left ..).trans (by linarith [frac_sum x n (P n ()), frac_nn (valid n) true])

/-- The reciprocal of the current score is the *least* terminal gross
wealth bound, over all schedules within the risk limit through today. -/
theorem gross_iff (interior : ∀ i b, 0 < frac x i (P i ()) b)
    (valid : ∀ i, P i () ∈ (stream R x).atDay i) (n : ℕ) (G : R) :
    GrossAt (stream R x) payoff P n G ↔ 1 / standing x P n ≤ G := by
  have bestP : Rates (stream R x) payoff P (rates x P) := retained_best valid
  have ok : Admissible (stream R x) payoff P :=
    fun i => (respects_iff (radius_pos R i).le).mpr (valid i)
  have pos := balance_pos interior valid n
  have available : 0 < standing x P n :=
    mul_pos pos (lt_min (interior n false) (interior n true))
  have base : 1 ≤ 1 / standing x P n := by
    rw [le_div_iff₀ available, one_mul]
    exact standing_le valid n
  by_cases hg : 1 ≤ G
  · have hp := zero_lt_one.trans_le hg
    have full : GrossAt (stream R x) payoff P n G ↔
        Centered ((stream R x).atDay n) payoff (P n) (G * balance (rates x P) n - 1) := by
      refine ⟨bestP.center_at ok hg, fun center => (bestP.gross_iff ok hg).mpr ?_⟩
      intro q b low w hw
      have high := centered_floor_iff.mp center q b low w hw
      rw [sub_add_cancel, mul_assoc] at high
      rwa [one_div, inv_mul_eq_div, div_le_iff₀' hp]
    rw [full, centered_iff (mul_pos hp pos), div_le_iff₀ available, standing, ← mul_assoc,
      mul_min_of_nonneg _ _ (mul_pos hp pos).le, le_min_iff]
    exact Bool.forall_bool
  refine iff_of_false (fun h => hg ?_) (fun h => hg (base.trans h))
  simpa [worldProfit, dayProfit] using
    h 0 (by intro i _ w _; simp [worldProfit, dayProfit]) _ (possible R x n)

/-- No one needs to know any expert's capital cap. Read the bound
from today's expert prices and their completed overnight discounts. -/
theorem competition [Fintype ι] (prior : ∀ k, 0 ≤ π k) (norm : ∑ k, π k = 1)
    (E : ι → Rule (Unit → R)) (x : Path) (n : ℕ) :
    GrossAt (stream R x) payoff (market E π x) n
      (1 / (∑ j, π j * standing x (repair x (E j x)) n)) := by
  let s (j : ι) := standing x (repair x (E j x)) n
  have pos (j : ι) : 0 < s j := standing_pos x (E j x) n
  have earned (j : ι) : CreditAt (stream R x) payoff (repair x (E j x)) n (s j) :=
    ⟨(pos j).le, standing_le (inside x _) n, fun _ =>
      (gross_iff (strict x _) (inside x _) n _).mpr le_rfl⟩
  have gain : 0 < ∑ j, π j * s j := by
    have h : 0 < ∑ j, π j := norm.symm ▸ zero_lt_one
    obtain ⟨j, good⟩ : ∃ j, 0 < π j := by
      by_contra! bad
      exact h.not_ge (sum_nonpos fun k _ => bad k)
    exact (mul_pos good (pos j)).trans_le
      (single_le_sum (f := fun k => π k * s k)
        (fun k _ => mul_nonneg (prior k) (pos k).le) (mem_univ j))
  simpa only [norm, market, s] using aggregate_gross (fun k => admissible x (E k x))
    (fun k => best x (E k x)) prior earned gain

end Rati.LogicalInduction.Branching.Pool
