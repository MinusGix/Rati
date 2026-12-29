/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BayesReverse

/-! # Posterior updates through a hidden intermediate variable

On observations of positive probability, Bayes reversal composes
in the opposite order. For observations that depend on only the
first component of an independent pair, the other component retains
its prior after every observation.
-/

noncomputable section
namespace Rati.Learning.Channel
open Real (log)

variable {Θ X Y Z A : Type*} [Fintype Θ] [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {G : Channel Y Z ℝ}
  {p q : ProbDist Y ℝ} {π : ProbDist Θ ℝ}

theorem reversal_comp_eq (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y Z ℝ)
    {z : Z} (hz : (G.comp K).marginal π z ≠ 0) :
    (G.comp K).reversal π z =
      (K.reversal π).comp (G.reversal (K.marginal π)) z := by
  ext θ
  apply mul_left_cancel₀ hz
  rw [reversal_bayes, comp_apply, comp_apply, marginal_comp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc _ (G.reversal _ z y), reversal_bayes, mul_right_comm, reversal_bayes]
  ring

/-- Add an arbitrary hidden coordinate that never affects the observations. -/
def ignoreSecond (K : Channel Θ Y ℝ) (X : Type*) : Channel (Θ × X) Y ℝ :=
  ⟨fun i => K i.1⟩

theorem ignoreSecond_marginal (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (ρ : ProbDist X ℝ) :
    (K.ignoreSecond X).marginal (π.prod ρ) = K.marginal π := by
  ext y
  simp only [marginal_apply, Fintype.sum_prod_type, ProbDist.prod_apply, ignoreSecond,
    ← Finset.sum_mul, ← Finset.mul_sum, ρ.sum_eq_one, mul_one]

theorem ignoreSecond_reversal (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (ρ : ProbDist X ℝ)
    (y : Y) :
    (K.ignoreSecond X).reversal (π.prod ρ) y = (K.reversal π y).prod ρ := by
  by_cases h : 0 < K.marginal π y
  · have hp : 0 < (K.ignoreSecond X).marginal (π.prod ρ) y := by
      rwa [ignoreSecond_marginal]
    rw [reversal_of_pos hp, reversal_of_pos h]
    ext i
    rw [posterior_apply, ignoreSecond_marginal, ProbDist.prod_apply,
      ProbDist.prod_apply, posterior_apply]
    simp only [ignoreSecond]
    ring
  have hp : ¬ 0 < (K.ignoreSecond X).marginal (π.prod ρ) y := by
    rwa [ignoreSecond_marginal]
  simp only [reversal, dite_eq_right hp, dite_eq_right h]

theorem ignoreSecond_expect (K : Channel Θ Y ℝ) (π : ProbDist Θ ℝ) (ρ : ProbDist X ℝ)
    (y : Y) (g : X → ℝ) :
    ((K.ignoreSecond X).reversal (π.prod ρ) y).expect (fun i => g i.2) = ρ.expect g := by
  rw [ignoreSecond_reversal, ProbDist.expect, Fintype.sum_prod_type]
  simp only [ProbDist.prod_apply, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul,
    ProbDist.sum_eq_one, one_mul, ProbDist.expect]

theorem map_fst_prod [DecidableEq Θ] (π : ProbDist Θ ℝ) (ρ : ProbDist X ℝ) :
    (π.prod ρ).map Prod.fst = π := by
  ext i
  simp [Fintype.sum_prod_type, ← Finset.mul_sum, ρ.sum_eq_one]

end Rati.Learning.Channel
