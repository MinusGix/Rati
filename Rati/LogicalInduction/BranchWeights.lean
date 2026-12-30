/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchUpdates
import Rati.LogicalInduction.UniversalWeights

/-!
# Exactly which one-step scores characterize safety?

Besides revisions, charge a weighted absolute distance to today's
midpoint. The weights must have unbounded total, to reject a wrong
constant. But the weights times the day's radius must have bounded
total, to accept a safe forecast. Together these conditions suffice.
-/

namespace Rati.LogicalInduction.Branching

open Universal Universal.Interval Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {P : Market Unit R} {x : Path} {w : ℕ → R}

/-- This score is fully known when the next price is posted.
The sequence of weights may include zeros. -/
def score (w : ℕ → R) (x : Path) (P : Market Unit R) (i : ℕ) :=
  revision P i + w i * |P i () - center R x i|

theorem score_iff (nn : ∀ i, 0 ≤ w i) (x : Path) (P : Market Unit R) :
    FiniteCost (score w x P) ↔ FiniteCost (revision P) ∧
      FiniteCost (fun i => w i * |P i () - center R x i|) :=
  finiteCost_add_iff (revision_nn P) (fun i => mul_nonneg (nn i) (abs_nonneg _))

theorem feedback (nn : ∀ i, 0 ≤ w i) (many : ¬ FiniteCost w)
    (precise : FiniteCost (fun i => w i * radius R i)) (x : Path) :
    Feedback (stream R x) payoff (tree R x).market (fun _ => w) (fun _ => radius R) := by
  refine ⟨fun _ => nn, fun _ => many, fun _ => precise, ?_⟩
  intro _ i _ v hv
  change |center R x i - v| ≤ radius R i
  rwa [abs_sub_comm]

/-- If total weight is bounded, an incorrect constant incurs finite cost. -/
theorem wrong_constant (x : Path) (cost : FiniteCost w) :
    FiniteCost (score w x (fun _ => payoff 2)) := by
  refine (cost.scale (by norm_num : (0 : R) ≤ 2)).of_eventually_le
    (fun i => add_nonneg (revision_nn _ _) (mul_nonneg (cost.1 i) (abs_nonneg _)))
    ⟨0, fun i _ => ?_⟩
  have hi := (initial R x _).mp ((stream R x).anti (Nat.zero_le i) (possible R x i))
  have diff : |2 - center R x i| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [score, revision, payoff, sub_self, abs_zero, zero_div, zero_add, mul_comm]
    using mul_le_mul_of_nonneg_right diff (cost.1 i)

/-- Even the safe target is always at least a quarter radius from
the midpoint. A score cannot charge these deviations too much. -/
theorem weight_cost (x : Path) (nn : ∀ i, 0 ≤ w i)
    (cost : FiniteCost (score w x (target R x))) :
    FiniteCost (fun i => w i * radius R i) := by
  have wt := ((score_iff nn _ _).mp cost).2
  refine (wt.scale (by norm_num : (0 : R) ≤ 4)).of_eventually_le
    (fun i => mul_nonneg (nn i) (radius_pos R i).le) ⟨0, fun i _ => ?_⟩
  have far : radius R i ≤ 4 * |target R x i () - center R x i| := by
    have h := side (by omega : i < i + (i + 1)) (possible R x _)
    change radius R i ≤ 4 * |center R x (i + (i + 1)) - center R x i|
    have a := le_abs_self (center R x (i + (i + 1)) - center R x i)
    have b := neg_le_abs (center R x (i + (i + 1)) - center R x i)
    split at h <;> linarith
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left far (nn i)

variable [Archimedean R]

theorem safe_iff_score (nn : ∀ i, 0 ≤ w i) (many : ¬ FiniteCost w)
    (precise : FiniteCost (fun i => w i * radius R i)) (x : Path) (P : Market Unit R) :
    IsLogicalInductorStream (stream R x) payoff Set.univ P ↔ FiniteCost (score w x P) := by
  have cap := fun n => finiteUpside_of_initial (A := Set.univ) (tree R x).bounded n
  have keep := persists_of_safe (target_safe R x)
  rw [(feedback nn many precise x).safe_iff (tree R x).live, and_iff_right cap,
    and_iff_right keep, variation_iff, score_iff nn, and_comm]
  exact and_congr_right fun _ => ⟨fun h => h (), fun h _ => h⟩

/-- Both weight restrictions are needed even on a single preassigned path. -/
theorem weights_iff (x : Path) (nn : ∀ i, 0 ≤ w i) :
    (∀ P, IsLogicalInductorStream (stream R x) payoff Set.univ P ↔ FiniteCost (score w x P)) ↔
      ¬ FiniteCost w ∧ FiniteCost (fun i => w i * radius R i) := by
  refine ⟨fun test => ⟨?_, weight_cost x nn ((test _).mp (target_safe R x))⟩,
    fun h => safe_iff_score nn h.1 h.2 x⟩
  intro cost
  have safe := (test _).mpr (wrong_constant x cost)
  obtain ⟨m, _, _, deep⟩ := depth_of_li safe
  have h := (initial R x _).mp ((stream R x).anti (Nat.zero_le m)
    (mem (radius_pos R m).le (deep m le_rfl)))
  exact (by norm_num : ¬ (2 : R) ≤ 1) h.2

/-- An unweighted midpoint term is sufficient. -/
theorem next_quote_iff (x : Path) (P : Market Unit R) :
    IsLogicalInductorStream (stream R x) payoff Set.univ P ↔
      FiniteCost (fun i => revision P i + |P i () - center R x i|) := by
  have many : ¬ FiniteCost (fun _ => (1 : R)) := by
    rintro ⟨_, B, cap⟩
    obtain ⟨n, big⟩ := exists_nat_gt B
    exact big.not_ge (by simpa using cap n)
  rw [safe_iff_score (fun _ => zero_le_one) many (by simpa using radius_cost R)]
  unfold score
  simp only [one_mul]

end Rati.LogicalInduction.Branching
