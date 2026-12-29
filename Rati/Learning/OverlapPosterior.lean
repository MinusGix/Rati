/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.JointOverlap
import Rati.Learning.BayesReverse

/-!
# Common mass as the expected smallest likelihood ratio

Take any prior with full support. The joint overlap of the laws in
a group is the predictive expectation of the smallest ratio of
posterior to prior on the group.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ Y : Type} [Fintype Θ] [Fintype Y] {S : Finset Θ}
  {π : ProbDist Θ ℝ}

def ratio (π : ProbDist Θ ℝ) (s : S.Nonempty) (p : Θ → ℝ) :=
  S.inf' s fun i => p i / π i

theorem ratio_continuous (π : ProbDist Θ ℝ) (s : S.Nonempty) : Continuous (ratio π s) :=
  Continuous.finset_inf'_apply (f := fun i (p : Θ → ℝ) => p i / π i)
    s fun i _ => (continuous_apply i).div_const _

theorem ratio_nonneg (π : ProbDist Θ ℝ) (s : S.Nonempty) (p : ProbDist Θ ℝ) :
    0 ≤ ratio π s p.prob :=
  (Finset.le_inf'_iff s _).mpr fun i _ => div_nonneg (p.nonneg i) (π.nonneg i)

theorem ratio_bound (π : ProbDist Θ ℝ) (s : S.Nonempty) (p : ProbDist Θ ℝ) :
    ‖ratio π s p.prob‖ ≤ 1 / π s.choose := by
  rw [Real.norm_of_nonneg (ratio_nonneg _ _ p)]
  exact (Finset.inf'_le _ s.choose_spec).trans
    (div_le_div_of_nonneg_right (p.le_one _) (π.nonneg _))

theorem ratio_pos (h : ∀ i, 0 < π i) (s : S.Nonempty) (p : ProbDist Θ ℝ) :
    0 < ratio π s p.prob ↔ ∀ i ∈ S, 0 < p i := by
  simp only [ratio, Finset.lt_inf'_iff, div_pos_iff_of_pos_right (h _)]

/-- No assumption about the probability of a particular signal is needed. -/
theorem expectation (h : ∀ i, 0 < π i) (s : S.Nonempty) (K : Channel Θ Y ℝ) :
    (K.marginal π).expect (fun y => ratio π s (K.reversal π y).prob) = mass K S := by
  apply Finset.sum_congr rfl
  intro y _
  have e (i) : K.marginal π y * (K.reversal π y i / π i) = K i y := by
    rw [← mul_div_assoc, reversal_bayes, mul_div_cancel_left₀ _ (h _).ne']
  change K.marginal π y * S.inf' s (fun i => K.reversal π y i / π i) = _
  apply le_antisymm
  · obtain ⟨i, m, v⟩ := at_min K (y := y) s
    rw [v, ← e i]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ m) ((K.marginal π).nonneg _)
  obtain ⟨i, m, v⟩ := Finset.exists_mem_eq_inf' s (fun i => K.reversal π y i / π i)
  rw [v, e]
  exact floor_le _ m _

end Rati.Learning.Channel.JointOverlap
