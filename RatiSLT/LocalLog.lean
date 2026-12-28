/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalFactor
import RatiSLT.LocalObservable
import RatiSLT.ProductLog

/-! # The first random correction to logarithmic learning

The deviation of twice the latent Bayes factor from log t is
exactly a direct-posterior log moment. The same correction with
opposite sign enters the second term of the latent risk.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {z : ℝ} {D : Design}
  {α : Type*} {L : Filter α} {n : α → ℕ} {a : (i : α) → Fin (n i) → Bool}

def logShift (z : ℝ) := 2 * ∫ u, Real.log u ∂gaussianReal z 1

def evidenceCorrection (d : ι → ℝ) (a : ι → Bool) :=
  Real.log (time d) - 2 * factor (likelihood d a)

def riskCorrection (d : ι → ℝ) (a : ι → Bool) :=
  Real.log (time d) * (Real.log (time d) * latentCost (likelihood d a) - 1)

theorem continuous_logShift : Continuous logShift := continuous_const.mul log_observable.continuous

private theorem direct_log {F : ℝ → ℝ} (hc : Continuous F) {r : ℝ} (hr : 0 < r) :
    direct F (fun x => Real.log (r * x)) = Real.log r * direct F 1 - latent F 1 := by
  rw [latent_eq_log hc, sub_neg_eq_add]
  have he : (∫ x in ProductModel.unitInterval, Real.log (r * x) * F x) =
      ∫ x in ProductModel.unitInterval, Real.log r * F x + Real.log x * F x := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with x hx
    rw [Real.log_mul hr.ne' hx, add_mul]
  rw [direct, he, integral_add (hc.integrableOn_Icc.const_mul _) (log_mul_integrable hc),
    integral_const_mul]
  simp only [direct, Pi.one_apply, one_mul]
  ring

theorem evidenceCorrection_eq (d : ι → ℝ) (a : ι → Bool) :
    evidenceCorrection d a = 2 * report d (tilt d a) Real.log := by
  have hc := continuous_likelihood d a
  have hp := direct_pos hc (likelihood_pos d a)
  rw [evidenceCorrection, report_eq, direct_log hc (root_pos _), sub_div,
    mul_div_cancel_right₀ _ hp.ne', root, Real.log_sqrt (time_pos d).le, factor]
  ring

theorem riskCorrection_eq (d : ι → ℝ) (a : ι → Bool) :
    riskCorrection d a = Real.log (time d) * latentCost (likelihood d a) *
      evidenceCorrection d a - Real.log (time d) * directCost (likelihood d a) := by
  have he := factor_identity (continuous_likelihood d a) (likelihood_pos d a)
  rw [riskCorrection, evidenceCorrection]
  linear_combination Real.log (time d) * he

theorem evidenceCorrection_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z)) :
    Tendsto (fun i => evidenceCorrection (D (n i)) (a i)) L (𝓝 (logShift z)) := by
  simp_rw [evidenceCorrection_eq]
  exact (log_observable.limit hd ht hz).const_mul 2

theorem riskCorrection_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z)) :
    Tendsto (fun i => riskCorrection (D (n i)) (a i)) L (𝓝 (logShift z)) := by
  have hd' : Tendsto (fun i => Real.log (time (D (n i))) *
      directCost (likelihood (D (n i)) (a i))) L (𝓝 0) := by
    have hh := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (time_top ht)).mul
      (square_tendsto hd ht hz)
    rw [zero_mul] at hh
    refine hh.congr fun i => ?_
    rw [Function.comp_apply, id_eq, ← mul_assoc, div_mul_cancel₀ _ (time_pos _).ne']
  have he := ((latent_tendsto hd ht hz).mul (evidenceCorrection_tendsto hd ht hz)).sub hd'
  rw [one_mul, sub_zero] at he
  simp_rw [riskCorrection_eq]
  exact he

end Rati.SLT.DiscountProbe.Local
