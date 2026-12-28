/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NormalThreshold
import RatiSLT.NormalOrder
import RatiSLT.CorrectionMean

/-! # Pricing the latent risk on its first random scale

The lower endpoint is -γ - log 2. The whole limiting distribution
above that endpoint can be calibrated by absolute normal quantiles,
including for moving prices.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
open NormalBand
variable {b x : ℝ} {p : ℕ → ℝ}

theorem logShift_zero : logShift 0 = -Real.eulerMascheroniConstant - Real.log 2 :=
  GaussianLog.variance_one

theorem logShift_report : IncreasingReport logShift := by
  refine ⟨continuous_logShift, fun {x y} => ?_, (log_observable.top
    Real.tendsto_log_atTop).const_mul_atTop two_pos⟩
  rw [logShift, logShift, mul_lt_mul_iff_right₀ two_pos]
  exact log_observable.lt_iff Real.log_neg_eq_log fun u v hu huv => by
    rw [← Real.log_abs u, ← Real.log_abs v]
    exact Real.log_lt_log (abs_pos.mpr hu) huv

def priceCorrection (D : Design) (n : ℕ) (p : ℝ) :=
  Real.log (time (D n)) * (Real.log (time (D n)) * p - 1)

def latentChance (P : Measure Ω) (D : Design)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (p : ℝ) :=
  P.real {ω | latentCost (likelihood (D n) (fun i => Y n i ω)) < p}

def correctionChance (P : Measure Ω) (D : Design)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (x : ℝ) :=
  P.real {ω | riskCorrection (D n) (fun i => Y n i ω) < x}

theorem chance_eq (P : Measure Ω) (D : Design)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (p : ℝ) :
    latentChance P D Y n p = correctionChance P D Y n (priceCorrection D n p) := by
  simp only [latentChance, correctionChance, riskCorrection, priceCorrection,
    mul_lt_mul_iff_right₀ (log_pos _), sub_lt_sub_iff_right]

theorem correction_curve (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    ThresholdCurve atTop (correctionChance P D Y) (below logShift) (logShift 0) := by
  have he := (corrections hx hd ht).continuous_comp (continuous_snd.comp continuous_snd)
  exact logShift_report.curve he

theorem latentChance_uniform (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p,
      |latentChance P D Y n p - below logShift (priceCorrection D n p)| < ε := by
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (correction_curve hx hd ht).uniform ε hε]
    with n hn p
  rw [chance_eq, abs_sub_comm, ← Real.dist_eq]
  exact hn _

theorem latentChance_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) (hb : 0 < b) :
    Tendsto (fun n => latentChance P D Y n (p n)) atTop (𝓝 (NormalBand.mass 0 b)) ↔
      Tendsto (fun n => priceCorrection D n (p n)) atTop (𝓝 (logShift b)) := by
  simp_rw [chance_eq]
  rw [← logShift_report.at_value hb.le]
  exact (correction_curve hx hd ht).finite_iff (logShift_report.lt.mpr
    (by rwa [abs_zero, abs_of_pos hb]))

theorem latentChance_zero_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => latentChance P D Y n (p n)) atTop (𝓝 0) ↔
      ∀ x > -Real.eulerMascheroniConstant - Real.log 2,
        ∀ᶠ n in atTop, priceCorrection D n (p n) < x := by
  simp_rw [chance_eq]
  rw [← logShift_zero]
  exact (correction_curve hx hd ht).zero_iff

theorem latentChance_one_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => latentChance P D Y n (p n)) atTop (𝓝 1) ↔
      Tendsto (fun n => priceCorrection D n (p n)) atTop atTop := by
  simp_rw [chance_eq]
  exact (correction_curve hx hd ht).one_iff

end Rati.SLT.DiscountProbe.Local
