/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorRisk

/-!
# From estimation to posterior decisions

A bound for any estimator of x controls the integrated squared error
of the posterior mean and a posterior draw of every target g whose
pairwise differences are bounded by a constant times those of x.
An estimator need never produce a valid parameter.
-/

noncomputable section
namespace Rati.SLT.PosteriorRisk

open MeasureTheory Rati.Learning

variable {W Y : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {x g F : W → ℝ} {L : ℝ}

theorem Moments.pairwise (hx : Moments μ S x F) (hg : Moments μ S g F) (hS : MeasurableSet S)
    (h : ∀ u ∈ S, ∀ v ∈ S, |g u - g v| ≤ L * |x u - x v|) {u : W} (hu : u ∈ S) :
    posteriorMean μ S (fun v => (g v - g u) ^ 2) F ≤
      L ^ 2 * posteriorMean μ S (fun v => (x v - x u) ^ 2) F := by
  have hr (f : W → ℝ) (v : W) : (f v - f u) ^ 2 * F v = F v * (f u - f v) ^ 2 := by ring
  unfold posteriorMean
  simp_rw [hr]
  rw [← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right ?_ (integral_nonneg hg.nonneg)
  refine setIntegral_mono_on (hg.loss_expansion _).1 ((hx.loss_expansion _).1.const_mul _)
    hS fun v hv => ?_
  have hl := pow_le_pow_left₀ (abs_nonneg _) (h u hu v hv) 2
  rw [sq_abs, mul_pow, sq_abs] at hl
  rw [mul_left_comm (L ^ 2)]
  exact mul_le_mul_of_nonneg_left hl (hg.nonneg _)

variable [Fintype Y] {p : W → ProbDist Y ℝ}
  (hx : ∀ y, Moments μ S x (fun w => p w y))
  (hg : ∀ y, Moments μ S g (fun w => p w y))
  (hS : MeasurableSet S)
  (h : ∀ u ∈ S, ∀ v ∈ S, |g u - g v| ≤ L * |x u - x v|)

include hx hg hS h

theorem drawRisk_le : drawRisk μ S g p ≤ L ^ 2 * drawRisk μ S x p := by
  unfold drawRisk ProbDist.expect
  rw [integral_finsetSum _ (fun y _ => (hg y).draw.1),
    integral_finsetSum _ (fun y _ => (hx y).draw.1), Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hg y).draw.1 ((hx y).draw.1.const_mul _) hS fun u hu => ?_
  rw [mul_left_comm (L ^ 2)]
  exact mul_le_mul_of_nonneg_left ((hx y).pairwise (hg y) hS h hu) ((p u).nonneg y)

theorem report_le (est : Y → ℝ) :
    risk μ S g p (report μ S g p) ≤ L ^ 2 * risk μ S x p est := by
  have he := drawRisk_le hx hg hS h
  rw [drawRisk_eq hg, drawRisk_eq hx, mul_left_comm (L ^ 2)] at he
  exact (le_of_mul_le_mul_left he (by norm_num)).trans
    (mul_le_mul_of_nonneg_left (optimal hx est) (sq_nonneg _))

/-- The same bound holds for every prior supported in S. For priors
with mass outside S the integrals use the unnormalized restriction. -/
theorem of_uniform_risk [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (est : Y → ℝ) (he : ∀ w ∈ S, (p w).expect (fun y => (est y - x w) ^ 2) ≤ C) :
    risk μ S g p (report μ S g p) ≤ L ^ 2 * C ∧
      drawRisk μ S g p ≤ 2 * (L ^ 2 * C) := by
  have hi : IntegrableOn (fun w => (p w).expect (fun y => (est y - x w) ^ 2)) S μ :=
    integrable_finsetSum _ fun y _ => ((hx y).loss_expansion (est y)).1
  have h₁ : risk μ S x p est ≤ C := by
    refine (setIntegral_mono_on hi (integrable_const _) hS he).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left hC ((measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ)
  have hr := (report_le hx hg hS h est).trans (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
  rw [drawRisk_eq hg]
  exact ⟨hr, mul_le_mul_of_nonneg_left hr (by norm_num)⟩

end Rati.SLT.PosteriorRisk
