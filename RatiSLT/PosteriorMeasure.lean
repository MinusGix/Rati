/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorVariation
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # The posterior measure of a finite experiment

Normalize the likelihood with respect to the prior. At an
impossible observation the result is the zero measure,
matching the convention used by posterior reports.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] (P : LawFamily W Y)
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : W → ℝ} {y : Y} {p q : unitInterval}

def posteriorDensity (μ : Measure W) [IsProbabilityMeasure μ] (y : Y) (w : W) :=
  ENNReal.ofReal (P.law w y / P.average μ y)

def posteriorMeasure (μ : Measure W) [IsProbabilityMeasure μ] (y : Y) :=
  μ.withDensity (P.posteriorDensity μ y)

theorem posteriorDensity_measurable (μ : Measure W) [IsProbabilityMeasure μ] (y : Y) :
    Measurable (P.posteriorDensity μ y) :=
  ((P.measurable y).div_const _).ennreal_ofReal

theorem posteriorDensity_real (μ : Measure W) [IsProbabilityMeasure μ] (y : Y) (w : W) :
    (P.posteriorDensity μ y w).toReal = P.law w y / P.average μ y :=
  ENNReal.toReal_ofReal (div_nonneg ((P.law w).nonneg _) ((P.average μ).nonneg _))

theorem posteriorMeasure_ac (μ : Measure W) [IsProbabilityMeasure μ] (y : Y) :
    P.posteriorMeasure μ y ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem posteriorMeasure_zero (hy : P.average μ y = 0) : P.posteriorMeasure μ y = 0 := by
  rw [posteriorMeasure, show P.posteriorDensity μ y = 0 by
    funext w; simp [posteriorDensity, hy]]
  simp

theorem posteriorMeasure_probability (hy : 0 < P.average μ y) :
    IsProbabilityMeasure (P.posteriorMeasure μ y) := by
  constructor
  rw [posteriorMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  unfold posteriorDensity
  rw [← ofReal_integral_eq_lintegral_ofReal ((P.integrable μ y).div_const _)
    (.of_forall fun w => div_nonneg ((P.law w).nonneg _) hy.le), integral_div,
    ← average_apply, div_self hy.ne', ENNReal.ofReal_one]

instance posteriorMeasure_finite (μ : Measure W) [IsProbabilityMeasure μ] (y : Y) :
    IsFiniteMeasure (P.posteriorMeasure μ y) := by
  rcases ((P.average μ).nonneg y).eq_or_lt with hy|hy
  · rw [P.posteriorMeasure_zero hy.symm]
    infer_instance
  let := P.posteriorMeasure_probability hy
  infer_instance

theorem posteriorMeasure_integral (μ : Measure W) [IsProbabilityMeasure μ] (g : W → ℝ) (y : Y) :
    (∫ w, g w ∂P.posteriorMeasure μ y) = P.posterior μ g y := by
  rw [posteriorMeasure,
    integral_withDensity_eq_integral_toReal_smul (P.posteriorDensity_measurable μ y)
      (.of_forall fun _ => ENNReal.ofReal_lt_top) g, posterior, PosteriorRisk.report, posteriorMean,
    setIntegral_univ, setIntegral_univ, ← average_apply, ← integral_div]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [P.posteriorDensity_real, smul_eq_mul]
  ring

omit [IsProbabilityMeasure μ] in
theorem integrable_likelihood_mul (hg : Integrable g μ) (y : Y) :
    Integrable (fun w => g w * P.law w y) μ := by
  refine hg.mul_bdd (c := 1) (P.measurable y).aestronglyMeasurable (.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg ((P.law w).nonneg _)]
  exact (P.law w).le_one _

theorem posteriorMeasure_integrable (hg : Integrable g μ) (y : Y) :
    Integrable g (P.posteriorMeasure μ y) := by
  rw [posteriorMeasure, integrable_withDensity_iff_integrable_smul'
    (P.posteriorDensity_measurable μ y) (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((P.integrable_likelihood_mul hg y).div_const (P.average μ y)).congr
    (.of_forall fun w => ?_)
  simp only [P.posteriorDensity_real, smul_eq_mul]
  ring

theorem average_zero_ae (hy : P.average μ y = 0) :
    ∀ᵐ w ∂μ, P.law w y = 0 :=
  (integral_eq_zero_iff_of_nonneg (fun w => (P.law w).nonneg y) (P.integrable μ y)).mp hy

theorem average_ac (h : μ ≪ ν) : AbsCont (P.average μ) (P.average ν) := by
  intro y hy he
  apply hy
  rw [average_apply]
  exact integral_eq_zero_of_ae (h.ae_le (P.average_zero_ae he))

theorem posteriorMeasure_mul (μ : Measure W) [IsProbabilityMeasure μ] (g : W → ℝ) (y : Y) :
    P.average μ y * (∫ w, g w ∂P.posteriorMeasure μ y) = ∫ w, g w * P.law w y ∂μ := by
  by_cases hy : P.average μ y = 0
  · rw [hy, zero_mul]
    exact (integral_eq_zero_of_ae ((P.average_zero_ae hy).mono fun _ he => by simp [he])).symm
  rw [posteriorMeasure_integral, posterior, PosteriorRisk.report, posteriorMean, setIntegral_univ,
    setIntegral_univ, ← average_apply, mul_div_cancel₀ _ hy]

end Rati.SLT.LawFamily
