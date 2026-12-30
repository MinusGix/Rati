/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalIntervalStability
import Rati.LogicalInduction.UniversalObservation

/-!
# Settling an overnight loss on nested intervals

All prices and costs are in the original ordered field. A quote
need only lie in the interval eventually. Singletons count as zero
change when both quotes are feasible. The two-date condition on
the evidence is independent of the chosen quote sequence.
-/

namespace Rati.LogicalInduction.Universal.Interval

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p : Unit → R} {c r : R} {P : Market Unit R} {i m n : ℕ} {V : R}

/-- Price feasibility is ordinary membership, including endpoints. -/
theorem respects_iff (nn : 0 ≤ r) :
    Respects (band c r) payoff p ↔ p () ∈ band c r := by
  have live : (band c r).Nonempty := ⟨_, left c nn⟩
  constructor
  · intro ok
    have lo := ok (Finsupp.single () 1) (c-r) (fun w hw => by
      simp only [value_single, one_mul, payoff]
      linarith [(abs_le.mp (show |w-c| ≤ r from hw)).1]) live
    have hi := ok (Finsupp.single () (-1)) (-(c+r)) (fun w hw => by
      simp only [value_single, neg_one_mul, payoff]
      linarith [(abs_le.mp (show |w-c| ≤ r from hw)).2]) live
    simp only [value_single, one_mul, neg_one_mul] at lo hi
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro mem q b low _
  simpa only [scalar_value, payoff] using low _ mem

namespace Bands

variable (a : Bands R)

/-- Each revision costs its absolute size in units of the old width. -/
def revision (P : Market Unit R) (i : ℕ) : R :=
  |P (i + 1) () - P i ()| / (2 * a.radius i)

theorem revision_nn (P : Market Unit R) (i : ℕ) : 0 ≤ a.revision P i :=
  div_nonneg (abs_nonneg _) (mul_nonneg zero_le_two (a.nn i))

theorem feasible_iff :
    Feasible a.worlds payoff P ↔ ∃ m, ∀ i ≥ m, P i () ∈ a.worlds.atDay i :=
  exists_congr (fun _ => forall_congr' fun i => forall_congr' fun _ => respects_iff (a.nn i))

theorem live (i : ℕ) : (a.worlds.atDay i).Nonempty :=
  ⟨_, left _ (a.nn i)⟩

/-- One explicit holding attains the full normalized movement simultaneously
on every night of positive width. It is zero on settled nights. -/
noncomputable def unitHolding : Trader Unit R := fun i => Finsupp.single () (2 * a.radius i)⁻¹

theorem unit_spread (i : ℕ) : Spread (a.worlds.atDay i) payoff (a.unitHolding i) 1 := by
  have nn := a.nn i
  rw [show a.worlds.atDay i = band (a.center i) (a.radius i) from rfl,
    spread_iff nn, unitHolding, Finsupp.single_eq_same, abs_of_nonneg (by positivity)]
  rcases nn.eq_or_lt with zero | pos
  · simp [← zero]
  rw [inv_mul_cancel₀ (by positivity)]

theorem full_tick (P : Market Unit R) (i : ℕ) : |tick P i (a.unitHolding i)| = a.revision P i := by
  have nn := a.nn i
  rw [tick, scalar_value, scalar_value, unitHolding, Finsupp.single_eq_same,
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity), inv_mul_eq_div, revision]

theorem revision_bound (var : VariationAt a.worlds payoff P m V) (hn : m ≤ n) :
    ∑ i ∈ Ico m n, a.revision P i ≤ V := by
  simpa only [full_tick] using var n hn (a.live n) a.unitHolding (fun i _ => a.unit_spread i)

theorem revision_cost (var : FiniteVariation a.worlds payoff P) : FiniteCost (a.revision P) := by
  obtain ⟨_, _, bound⟩ := var
  exact FiniteCost.of_tail (a.revision_nn P) (fun _ hn => a.revision_bound bound hn)

/-- Feasibility on both dates handles a zero denominator. -/
theorem revision_mul (now : P i () ∈ a.worlds.atDay i)
    (next : P (i + 1) () ∈ a.worlds.atDay (i + 1)) :
    |P (i + 1) () - P i ()| = 2 * a.radius i * a.revision P i := by
  rcases (a.nn i).eq_or_lt with zero | pos
  · have x : |P i () - a.center i| ≤ a.radius i := now
    have y : |P (i + 1) () - a.center i| ≤ a.radius i :=
      a.worlds.anti (Nat.le_succ _) next
    have same := (sub_eq_zero.mp (abs_nonpos_iff.mp (y.trans zero.ge))).trans
      (sub_eq_zero.mp (abs_nonpos_iff.mp (x.trans zero.ge))).symm
    rw [same, sub_self, abs_zero, ← zero, mul_zero, zero_mul]
  rw [revision, mul_div_cancel₀ _ (by positivity)]

theorem variation_bound (inside : ∀ i ≥ m, P i () ∈ a.worlds.atDay i)
    (cap : ∀ n ≥ m, ∑ i ∈ Ico m n, a.revision P i ≤ V) :
    VariationAt a.worlds payoff P m V := by
  intro n hn _ H unit
  refine le_trans (sum_le_sum ?_) (cap n hn)
  intro i hi
  have mi := (mem_Ico.mp hi).1
  exact a.tick_le (a.revision_nn P i)
    (a.revision_mul (inside i mi) (inside _ (mi.trans (Nat.le_succ _)))).le (unit i hi)

theorem variation_iff (ok : Feasible a.worlds payoff P) :
    FiniteVariation a.worlds payoff P ↔ FiniteCost (a.revision P) := by
  refine ⟨a.revision_cost, ?_⟩
  obtain ⟨m, inside⟩ := a.feasible_iff.mp ok
  rintro ⟨nn, B, bound⟩
  refine ⟨m, B, a.variation_bound inside fun n _ => ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg
    (fun _ h => mem_range.mpr (mem_Ico.mp h).2) (fun _ _ _ => nn _)).trans (bound n)

theorem updates_iff [Archimedean R] (settle : Resolves a.worlds payoff) :
    IsLogicalInductorStream a.worlds payoff Set.univ P ↔
      Persists a.worlds payoff ∧ (∃ m, ∀ i ≥ m, P i () ∈ a.worlds.atDay i) ∧
        FiniteCost (a.revision P) := by
  rw [settle.safe_iff, and_iff_right (fun n => finiteUpside_of_initial a.bounded n),
    ← a.feasible_iff]
  exact and_congr_right fun _ => and_congr_right fun ok => a.variation_iff ok

end Bands
end Rati.LogicalInduction.Universal.Interval
