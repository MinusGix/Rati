/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorMeasure

/-! # Changing the prior inside a posterior

The likelihood cancels in the posterior density ratio.
The remaining factor is the ratio of predictive probabilities.
Absolute continuity of the priors passes to the posteriors.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] (P : LawFamily W Y)
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : W → ℝ} {y : Y} {p q : unitInterval}

def posteriorRatio (μ ν : Measure W) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (y : Y) (w : W) :=
  μ.rnDeriv ν w * ENNReal.ofReal (P.average ν y / P.average μ y)

theorem posteriorRatio_measurable (μ ν : Measure W) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (y : Y) : Measurable (P.posteriorRatio μ ν y) :=
  (Measure.measurable_rnDeriv μ ν).mul_const _

theorem average_positive (h : μ ≪ ν) (hy : 0 < P.average μ y) : 0 < P.average ν y :=
  lt_of_le_of_ne ((P.average ν).nonneg _) (P.average_ac h y hy.ne').symm

theorem posteriorRatio_eq (h : μ ≪ ν) (hy : 0 < P.average μ y) :
    P.posteriorDensity ν y * P.posteriorRatio μ ν y = μ.rnDeriv ν * P.posteriorDensity μ y := by
  have hv := P.average_positive h hy
  funext w
  simp only [Pi.mul_apply, posteriorDensity, posteriorRatio]
  rw [mul_left_comm, ← ENNReal.ofReal_mul (div_nonneg ((P.law w).nonneg _) hv.le),
    div_mul_div_cancel₀ hv.ne']

theorem withDensity_posteriorRatio (h : μ ≪ ν) (y : Y) :
    (P.posteriorMeasure ν y).withDensity (P.posteriorRatio μ ν y) =
      P.posteriorMeasure μ y := by
  rcases ((P.average μ).nonneg y).eq_or_lt with hy|hy
  · have h₀ : P.posteriorRatio μ ν y = 0 := by
      funext w
      simp [posteriorRatio, ← hy]
    rw [h₀, P.posteriorMeasure_zero hy.symm]
    simp
  rw [posteriorMeasure, ← withDensity_mul _ (P.posteriorDensity_measurable _ _)
    (P.posteriorRatio_measurable _ _ _), P.posteriorRatio_eq h hy,
    withDensity_mul _ (Measure.measurable_rnDeriv _ _) (P.posteriorDensity_measurable _ _),
    Measure.withDensity_rnDeriv_eq _ _ h]
  rfl

theorem posterior_ac (h : μ ≪ ν) (y : Y) : P.posteriorMeasure μ y ≪ P.posteriorMeasure ν y := by
  rw [← P.withDensity_posteriorRatio h y]
  exact withDensity_absolutelyContinuous _ _

theorem posterior_rn (h : μ ≪ ν) (y : Y) :
    (P.posteriorMeasure μ y).rnDeriv (P.posteriorMeasure ν y) =ᵐ[P.posteriorMeasure μ y]
      P.posteriorRatio μ ν y := by
  apply (P.posterior_ac h y).ae_le
  rw [← P.withDensity_posteriorRatio h y]
  exact Measure.rnDeriv_withDensity _ (P.posteriorRatio_measurable _ _ _)

theorem posterior_llr (h : μ ≪ ν) (hy : 0 < P.average μ y) :
    llr (P.posteriorMeasure μ y) (P.posteriorMeasure ν y) =ᵐ[P.posteriorMeasure μ y]
      fun w => llr μ ν w - log (P.average μ y / P.average ν y) := by
  have hv := P.average_positive h hy
  filter_upwards [P.posterior_rn h y,
    (P.posteriorMeasure_ac μ y).ae_le (exp_llr_of_ac μ ν h)] with w hw he
  change log (((P.posteriorMeasure μ y).rnDeriv (P.posteriorMeasure ν y)) w).toReal = _
  rw [hw, posteriorRatio, ENNReal.toReal_mul, ← he,
    ENNReal.toReal_ofReal (div_pos hv hy).le, log_mul (exp_pos _).ne' (div_pos hv hy).ne',
    log_exp, ← inv_div, log_inv, sub_eq_add_neg]

end Rati.SLT.LawFamily
