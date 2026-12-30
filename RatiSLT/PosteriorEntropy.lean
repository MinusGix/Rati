/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorDensityRatio

/-! # The KL chain rule for a finite observation and a measurable parameter

The two priors use the same likelihood. Their relative entropy
splits into the relative entropy of the predictive laws and the
mean relative entropy of their posterior measures. The first
predictive law supplies the weights.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] (P : LawFamily W Y)
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : W → ℝ} {y : Y} {p q : unitInterval}

def posteriorKL (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (y : Y) :=
  (InformationTheory.klDiv (P.posteriorMeasure μ y) (P.posteriorMeasure ν y)).toReal

def meanPosteriorKL (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :=
  (P.average μ).expect (P.posteriorKL μ ν)

theorem posteriorKL_finite (h : InformationTheory.klDiv μ ν ≠ ∞) (y : Y) :
    InformationTheory.klDiv (P.posteriorMeasure μ y) (P.posteriorMeasure ν y) ≠ ∞ := by
  obtain ⟨ha, hi⟩ := InformationTheory.klDiv_ne_top_iff.mp h
  refine InformationTheory.klDiv_ne_top_iff.mpr ⟨P.posterior_ac ha y, ?_⟩
  rcases ((P.average μ).nonneg y).eq_or_lt with hy|hy
  · rw [P.posteriorMeasure_zero hy.symm]
    exact integrable_zero_measure
  exact ((P.posteriorMeasure_integrable hi y).sub (integrable_const _)).congr
    (P.posterior_llr ha hy).symm

theorem posteriorKL_eq (h : InformationTheory.klDiv μ ν ≠ ∞) (hy : 0 < P.average μ y) :
    P.posteriorKL μ ν y = (∫ w, llr μ ν w ∂P.posteriorMeasure μ y) -
      log (P.average μ y / P.average ν y) := by
  obtain ⟨ha, hi⟩ := InformationTheory.klDiv_ne_top_iff.mp h
  have := P.posteriorMeasure_probability hy
  have := P.posteriorMeasure_probability (P.average_positive ha hy)
  rw [posteriorKL, InformationTheory.toReal_klDiv_of_measure_eq (P.posterior_ac ha y)
    (by simp), integral_congr_ae (P.posterior_llr ha hy),
    integral_sub (P.posteriorMeasure_integrable hi y) (integrable_const _)]
  simp

theorem posteriorKL_weight (h : InformationTheory.klDiv μ ν ≠ ∞) (y : Y) :
    P.average μ y * log (P.average μ y / P.average ν y) + P.average μ y * P.posteriorKL μ ν y =
      ∫ w, llr μ ν w * P.law w y ∂μ := by
  rw [← P.posteriorMeasure_mul]
  rcases ((P.average μ).nonneg y).eq_or_lt with hy|hy
  · simp [← hy]
  rw [P.posteriorKL_eq h hy]
  ring

theorem kl_chain (h : InformationTheory.klDiv μ ν ≠ ∞) :
    (InformationTheory.klDiv μ ν).toReal =
      klDiv (P.average μ) (P.average ν) + P.meanPosteriorKL μ ν := by
  obtain ⟨ha, hi⟩ := InformationTheory.klDiv_ne_top_iff.mp h
  rw [InformationTheory.toReal_klDiv_of_measure_eq ha (by simp), klDiv,
    meanPosteriorKL, ProbDist.expect, ← Finset.sum_add_distrib]
  simp_rw [P.posteriorKL_weight h]
  rw [← integral_finsetSum _ (fun y _ => P.integrable_likelihood_mul hi y)]
  simp only [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]

theorem meanPosteriorKL_nonneg (μ ν : Measure W) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : 0 ≤ P.meanPosteriorKL μ ν :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ((P.average μ).nonneg _) ENNReal.toReal_nonneg

theorem kl_chain_bounds (h : InformationTheory.klDiv μ ν ≠ ∞) :
    klDiv (P.average μ) (P.average ν) ∈ Icc (0 : ℝ) (InformationTheory.klDiv μ ν).toReal ∧
    P.meanPosteriorKL μ ν ∈ Icc (0 : ℝ) (InformationTheory.klDiv μ ν).toReal := by
  have hl := klDiv_nonneg (P.average_ac (InformationTheory.klDiv_ne_top_iff.mp h).1)
  have hr := P.meanPosteriorKL_nonneg μ ν
  rw [P.kl_chain h]
  exact ⟨⟨hl, le_add_of_nonneg_right hr⟩, hr, le_add_of_nonneg_left hl⟩

end Rati.SLT.LawFamily
