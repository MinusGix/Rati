/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ForecastLoss
import Rati.Learning.InformationRecovery

/-!
# A uniform recovery estimate from one quadratic score

Draw an original observation from its conditional law given the
saved label. The rowwise simulation error is controlled by the
squared error of the state's posterior coordinate.
-/

noncomputable section
namespace Rati.Learning.Channel.Forecast
open Set Rati.Math DecisionTest Filter
open scoped Topology

variable {Θ Y M : Type} [Fintype Θ] [Fintype Y] [Fintype M]
  (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) (G : Channel Y M ℝ)

private theorem mean_square (p : ProbDist Y ℝ) (f : Y → ℝ) :
    (p.expect f)^2 ≤ p.expect (fun y => (f y)^2) := by
  have l : p.expect (fun y => 2 * p.expect f * f y - (p.expect f)^2) ≤
      p.expect (fun y => (f y)^2) :=
    p.expect_mono fun y => by nlinarith only [sq_nonneg (f y - p.expect f)]
  rw [ProbDist.expect_sub, ProbDist.expect_const_mul, ProbDist.expect_const] at l
  linarith only [l]

/-- Conditional on the original output, average the change of one
posterior coordinate over all possible saved labels. -/
theorem row_change (i : Θ) (y : Y) :
    π i * (K i y - recovered π K G i y) =
      K.marginal π y * (G y).expect fun m =>
        K.reversal π y i - (G.comp K).reversal π m i := by
  rw [ProbDist.expect_sub, ProbDist.expect_const, mul_sub, mul_sub, reversal_bayes]
  congr 1
  rw [recovered, comp_apply, ProbDist.expect, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc, ← reversal_bayes, marginal_comp, mul_right_comm, reversal_bayes, mul_assoc]

theorem row_bound (i : Θ) :
    2 * π i * tvDist (K i) (recovered π K G i) ≤
      (K.marginal π).expect fun y => (G y).expect fun m =>
        |K.reversal π y i - (G.comp K).reversal π m i| := by
  rw [tvDist, ← mul_assoc]
  have e : 2 * π i * (1 / 2) = π i := by ring
  rw [e, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  rw [← abs_of_nonneg (π.nonneg i), ← abs_mul, row_change, abs_mul,
    abs_of_nonneg ((K.marginal π).nonneg _)]
  apply mul_le_mul_of_nonneg_left _ ((K.marginal π).nonneg y)
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro m _
  rw [abs_mul, abs_of_nonneg ((G y).nonneg _)]

theorem square_row (i : Θ) :
    (2 * π i * tvDist (K i) (recovered π K G i))^2 ≤
      2 * (ideal π K - ideal π (G.comp K)) := by
  refine (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by norm_num) (π.nonneg _))
    (tvDist_nonneg _ _)) (row_bound π K G i) 2).trans ((mean_square _ _).trans ?_)
  rw [lost, ← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro y
  refine (mean_square _ _).trans ?_
  rw [← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro m
  rw [sq_abs, error, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact Finset.single_le_sum (f := fun j =>
    (K.reversal π y j - (G.comp K).reversal π m j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable [Nonempty Θ] [Nonempty Y]

/-- In particular one fixed prior and one forecast pin down every
subsequent payoff. The bound is uniform in both alphabets. -/
theorem comparison {c : ℝ} (b : 0 < c) (h : ∀ i, c ≤ π i) :
    2 * c^2 * ((G.comp K).deficiency K)^2 ≤ ideal π K - ideal π (G.comp K) ∧
    ideal π K - ideal π (G.comp K) ≤ (G.comp K).deficiency K := by
  refine ⟨?_, lower _ _ _⟩
  let t := Real.sqrt (2 * (ideal π K - ideal π (G.comp K)))
  have s : t^2 = 2 * (ideal π K - ideal π (G.comp K)) :=
    Real.sq_sqrt (mul_nonneg (by norm_num) (sub_nonneg.mpr (monotone π K G)))
  have e : (G.comp K).deficiency K ≤ t / (2 * c) := by
    refine simulates_iff_deficiency.mp ⟨G.reversal (K.marginal π), fun i => ?_⟩
    apply (le_div_iff₀' (by positivity : 0 < 2 * c)).mpr
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h i) (by norm_num : (0 : ℝ) ≤ 2)) (tvDist_nonneg _ _)).trans ?_
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [s]
    exact square_row π K G i
  have u := (le_div_iff₀' (by positivity : 0 < 2 * c)).mp e
  have q := pow_le_pow_left₀ (mul_nonneg (by positivity) deficiency_nonneg) u 2
  rw [s] at q
  linarith only [q]

end Rati.Learning.Channel.Forecast
