/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CorrectionLimit
import Rati.Learning.GaussianLog

/-! # The Euler constant in the mean posterior risk

For t = 2 + sum d², the mean latent risk is
1/log t - γ/(log t)² + o((log t)⁻²).
Twice the mean Bayes factor is log t + γ + o(1).
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}

def meanLatent (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) :=
  ∫ ω, latentCost (likelihood (D n) (fun i => Y n i ω)) ∂P

def meanFactor (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) :=
  ∫ ω, factor (likelihood (D n) (fun i => Y n i ω)) ∂P

theorem mean_logShift :
    (∫ z, logShift z ∂gaussianReal 0 1) = -Real.eulerMascheroniConstant :=
  GaussianLog.shifted

theorem meanLatent_second (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => Real.log (time (D n)) *
      (Real.log (time (D n)) * meanLatent P D Y n - 1)) atTop
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  have h := (riskCorrection_moment hx hd ht 1).2
  simp only [pow_one, mean_logShift] at h
  refine h.congr fun n => ?_
  have hi := (hx n).joint_law.integrable_comp_of_integrable
    (g := fun a => latentCost (likelihood (D n) a)) Integrable.of_finite
  change Integrable (fun ω => latentCost (likelihood (D n) (fun i => Y n i ω))) P at hi
  simp only [riskCorrection]
  rw [integral_const_mul, integral_sub (hi.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  rfl

theorem meanFactor_second (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => 2 * meanFactor P D Y n - Real.log (time (D n))) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
  have h := (evidenceCorrection_moment hx hd ht 1).neg
  simp only [pow_one, mean_logShift, neg_neg] at h
  refine h.congr fun n => ?_
  have hi := (hx n).joint_law.integrable_comp_of_integrable
    (g := fun a => factor (likelihood (D n) a)) Integrable.of_finite
  change Integrable (fun ω => factor (likelihood (D n) (fun i => Y n i ω))) P at hi
  simp only [evidenceCorrection]
  rw [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul, neg_sub]
  rfl

theorem mean_correction_signs (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    ∀ᶠ n in atTop, meanLatent P D Y n < 1 / Real.log (time (D n)) ∧
      Real.log (time (D n)) / 2 < meanFactor P D Y n := by
  have hp := one_half_pos.trans Real.one_half_lt_eulerMascheroniConstant
  filter_upwards [(meanLatent_second hx hd ht).eventually (gt_mem_nhds (neg_neg_of_pos hp)),
    (meanFactor_second hx hd ht).eventually (lt_mem_nhds hp)] with n hl hu
  rw [lt_div_iff₀' (log_pos _), div_lt_iff₀' zero_lt_two]
  exact ⟨sub_neg.mp (neg_of_mul_neg_right hl (log_pos _).le), sub_pos.mp hu⟩

end Rati.SLT.DiscountProbe.Local
