/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EqualMeanRates

/-! # The rate with a uniform distribution of the mean

At a price just below the learning threshold the slower logarithmic
factor depends on the ratio to the threshold, even for prices which
are not powers of the exposure.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {ρ : ProbabilityMeasure Population}
open SingularLearningTheory Real
variable {p z t : unitInterval} {δ : ℝ}
variable {l q κ : ℝ}
open ConfidenceRadius
variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)

theorem scale_power (n : ℕ) (S : Schedule) (C : ℕ → ℝ) (z : unitInterval) :
    predictionScale S C (1 + (1 + z.val)) 1 n =
      C n / S.exposure n ^ (1 + z.val / 2) := by
  change C n * weightedScale S _ _ n = _
  rw [weightedScale_power, show (1 + (1 + z.val)) / 2 = 1 + z.val / 2 by ring, div_eq_mul_inv (C n)]

include hi hs hp

theorem uniform_rate (hc : Tendsto C atTop atTop)
    (h : Tendsto (fun n => C n / S.exposure n ^ (1 + z.val / 2)) atTop (𝓝 0))
    (ha : 0 < a) (hC : ∀ᶠ n in atTop, a * S.exposure n ^ ((1 + z.val) / 2) ≤ C n) :
    let s := fun n => C n / S.exposure n ^ (1 + z.val / 2)
    bestRisk S (equalMeanPrior p uniformWeight z) C =Θ[atTop]
      fun n => s n * (-log (s n)) ^ (1 + z.val / 2) := by
  have he := funext (fun n => scale_power n S C z)
  rw [← he] at h
  have h₁ := equalMean_rate hi hs hp hc uniformWeight_volume zero_lt_one h ha hC
  change bestRisk _ _ _ =Θ[atTop] (fun n =>
    predictionScale S C (1 + (1 + z.val)) 1 n *
      (-log (predictionScale S C (1 + (1 + z.val)) 1 n)) ^ ((1 + (1 + z.val)) / 2)) at h₁
  rwa [he, show (1 + (1 + z.val)) / 2 = 1 + z.val / 2 by ring] at h₁


theorem uniform_power_rate (hδ : (1 + z.val) / 2 ≤ δ) (hu : δ < 1 + z.val / 2) :
    bestRisk S (equalMeanPrior p uniformWeight z) (fun n => S.exposure n ^ δ)
      =Θ[atTop] fun n => S.exposure n ^ (δ - (1 + z.val / 2)) *
        log (S.exposure n) ^ (1 + z.val / 2) := by
  let A := 1 + z.val / 2
  have hz := z.property.1
  have h₀ : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hc : Tendsto (fun n => S.exposure n ^ δ) atTop atTop :=
    (tendsto_rpow_atTop h₀).comp hs.exposure
  have ht : Tendsto (fun n => S.exposure n ^ δ / S.exposure n ^ A) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hu)).comp hs.exposure).congr' ?_
    filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0)] with n hn
    rw [Function.comp_apply, neg_sub, rpow_sub hn]
  have hl : ∀ᶠ n in atTop, 1 * S.exposure n ^ ((1 + z.val) / 2) ≤ S.exposure n ^ δ := by
    filter_upwards [hs.exposure.eventually (eventually_ge_atTop 1)] with n hn
    rw [one_mul]
    exact rpow_le_rpow_of_exponent_le hn hδ
  have ha : 0 < A - δ := sub_pos.mpr hu
  have he := uniform_rate hi hs hp hc ht one_pos hl
  refine (he.const_mul_right (c := ((A - δ) ^ A)⁻¹) (by positivity)).trans_eventuallyEq ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
  have hn' := zero_lt_one.trans hn
  change ((A - δ) ^ A)⁻¹ * (S.exposure n ^ δ / S.exposure n ^ A *
      (-log (S.exposure n ^ δ / S.exposure n ^ A)) ^ A) =
    S.exposure n ^ (δ - A) * log (S.exposure n) ^ A
  rw [← rpow_sub hn', log_rpow hn', ← neg_mul, neg_sub, mul_rpow ha.le (log_pos hn).le]
  field_simp

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
