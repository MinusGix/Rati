/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikePosterior
import RatiSLT.ProbeMoments

/-! # A true prior atom in discount-probe experiments

The moment and likelihood bounds are uniform over all finite designs
in the unit interval, including unequal signs and intensities.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℝ} {u v : ℝ}
  {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g f : W → ℝ} {w₀ : W} {l m a b B : ℝ}

theorem ratio_second (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    (probeChannel d u).expect (fun x => (likelihood d x v / likelihood d x u) ^ 2) ≤
      Real.exp (2 * ((2 + strength d) * (v - u) ^ 2)) := by
  have hB := strength_nonneg d
  have hk := curvature_pos
  have hn : 0 ≤ divergence d u v := le_trans (by positivity) (divergence_bounds hd hu hv).1
  have he (x : ι → Bool) : (likelihood d x v / likelihood d x u) ^ 2 ≤
      Real.exp (2 * (v - u) * score d u x) := by
    rw [likelihood_ratio, sq, ← Real.exp_add, Real.exp_le_exp]
    linarith
  refine ((probeChannel d u).expect_mono he).trans ?_
  rw [score_mgf, Real.exp_le_exp]
  refine (divergence_upper _ _ _).trans ?_
  rw [add_sub_cancel_left]
  nlinarith only [sq_nonneg (v - u)]

def probeRatio (d : ι → ℝ) (u : ℝ) (f : W → ℝ) (x : ι → Bool) (w : W) :=
  likelihood d x (f w) / likelihood d x u

def spikeBudget (d : ι → ℝ) (u : ℝ) (x : ι → Bool) :=
  score d u x ^ 2 / (2 + strength d) / (2 * curvature) + 8 * curvature

theorem spike_experiment (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    Spike.Experiment (probeChannel d u).toPMF.toMeasure S (fun w => (f w - u) ^ 2)
      (2 + strength d) (curvature / 2) 2 (curvature / 2)
      (Real.exp (4 * curvature ^ 2) * Real.sqrt 2) (probeRatio d u f) (spikeBudget d u) := by
  have hB := strength_nonneg d
  have hk := curvature_pos
  refine ⟨measurable_from_prod_countable_right fun x =>
    (measurable_likelihood hf d x).div_const (likelihood d x u), fun x w _ =>
    (div_pos (likelihood_pos _ _ _) (likelihood_pos _ _ _)).le,
    fun w _ => ⟨Integrable.of_finite, ?_⟩, fun w hw => ⟨Integrable.of_finite, ?_⟩,
    ⟨Integrable.of_finite, ?_⟩, ae_of_all _ fun x w hw => ?_⟩
  · rw [ProbDist.integral_toPMF, ProbDist.expect]
    refine Eq.trans ?_ (probeChannel d (f w)).sum_eq_one
    exact Finset.sum_congr rfl fun x _ => mul_div_cancel₀ _ (likelihood_pos d x u).ne'
  · rw [ProbDist.integral_toPMF]
    exact ratio_second hd hu (hb w hw)
  · have he (x : ι → Bool) : Real.exp (curvature / 2 * spikeBudget d u x) =
        Real.exp (4 * curvature ^ 2) * Real.exp (score d u x ^ 2 / (4 * (2 + strength d))) := by
      rw [← Real.exp_add]
      congr 1
      unfold spikeBudget
      field_simp
      ring
    rw [ProbDist.integral_toPMF]
    simp_rw [he]
    rw [ProbDist.expect_const_mul]
    exact mul_le_mul_of_nonneg_left (score_exp_square d u) (Real.exp_pos _).le
  · have hs : score d u x ^ 2 ≤ score d u x ^ 2 / (2 + strength d) * (2 + strength d) :=
      (div_mul_cancel₀ _ (by positivity : 2 + strength d ≠ 0)).ge
    exact (likelihood_bounds hd hu hs (hb w hw)).2

omit [DecidableEq ι] in
theorem probeRatio_cost (μ : Measure W) (S : Set W) (g f : W → ℝ)
    (d : ι → ℝ) (u : ℝ) (x : ι → Bool) :
    posteriorMean μ S g (probeRatio d u f x) = designCost μ S g f d x := by
  unfold probeRatio designCost
  simp only [div_eq_inv_mul]
  exact posteriorMean_scale (inv_ne_zero (likelihood_pos d x u).ne')

end Rati.SLT.DiscountProbe
