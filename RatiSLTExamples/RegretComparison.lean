/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UniformRates

/-! # Two rates below the learning threshold

Dividing the critical price by a log power gives an iterated
log correction. At the same polynomial price, moving more
individuals by a smaller amount improves the rate strictly.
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
variable {β : ℝ}
include hi hs hp

theorem uniform_log_rate (hβ : 0 < β) (z : unitInterval) :
    bestRisk S (equalMeanPrior p uniformWeight z)
      (fun n => S.exposure n ^ (1 + z.val / 2) / log (S.exposure n) ^ β)
      =Θ[atTop] fun n => log (log (S.exposure n)) ^ (1 + z.val / 2) /
        log (S.exposure n) ^ β := by
  let A := 1 + z.val / 2
  let C := fun n => S.exposure n ^ A / log (S.exposure n) ^ β
  have hz := z.property.1
  have hl : ∀ᶠ n in atTop, 1 * S.exposure n ^ ((1 + z.val) / 2) ≤ C n := by
    have h := ((isLittleO_log_rpow_rpow_atTop β (half_pos one_pos)).tendsto_div_nhds_zero.comp
      hs.exposure).eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1), h] with n hn hh
    have hn' := zero_lt_one.trans hn
    have h₀ := log_pos hn
    have h₁ := (div_lt_one (rpow_pos_of_pos hn' (1 / 2))).mp hh
    rw [one_mul]
    refine (le_div_iff₀ (rpow_pos_of_pos h₀ β)).mpr ?_
    refine (mul_le_mul_of_nonneg_left h₁.le (rpow_pos_of_pos hn' _).le).trans_eq ?_
    rw [← rpow_add hn', show (1 + z.val) / 2 + 1 / 2 = A by unfold A; ring]
  have hc : Tendsto C atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop (by positivity : 0 < (1 + z.val) / 2)).comp hs.exposure)
    filter_upwards [hl] with n hn
    simpa only [one_mul, Function.comp_apply] using hn
  have he : ∀ᶠ n in atTop, C n / S.exposure n ^ A = (log (S.exposure n) ^ β)⁻¹ := by
    filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
    have hn' := zero_lt_one.trans hn
    have h₀ := log_pos hn
    unfold C
    field_simp
  have ht : Tendsto (fun n => C n / S.exposure n ^ A) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hβ).comp
      (tendsto_log_atTop.comp hs.exposure))).congr' (he.mono fun n hn => hn.symm)
  have h := uniform_rate hi hs hp hc ht one_pos hl
  refine (h.const_mul_right (c := (β ^ A)⁻¹) (by positivity)).trans_eventuallyEq ?_
  filter_upwards [he, (tendsto_log_atTop.comp hs.exposure).eventually (eventually_gt_atTop 1)]
    with n hn hm
  change 1 < log (S.exposure n) at hm
  have h₀ := zero_lt_one.trans hm
  change (β ^ A)⁻¹ * (C n / S.exposure n ^ A * (-log (C n / S.exposure n ^ A)) ^ A) =
    log (log (S.exposure n)) ^ A / log (S.exposure n) ^ β
  rw [hn, log_inv, neg_neg, log_rpow h₀, mul_rpow hβ.le (log_pos hm).le]
  field_simp


theorem equalMean_faster (hzt : z.val < t.val)
    (hδ : (1 + t.val) / 2 ≤ δ) (hu : δ < 1 + z.val / 2) :
    let ρ := equalMeanPrior p uniformWeight z
    let σ := equalMeanPrior p uniformWeight t
    let C := fun n => S.exposure n ^ δ
    (ρ : Measure Population).map (moment 1) = (σ : Measure Population).map (moment 1) ∧
      bestRisk S σ C =o[atTop] bestRisk S ρ C := by
  have hz := uniform_power_rate hi hs hp (z := z) (by linarith : (1 + z.val) / 2 ≤ δ) hu
  have ht := uniform_power_rate hi hs hp hδ (by linarith)
  refine ⟨equalMeanPrior_law _ _ _ _, ht.trans_isLittleO (IsLittleO.trans_isBigO ?_ hz.2)⟩
  have ha : 0 < t.val / 2 - z.val / 2 := by linarith
  have he := hs.exposure.eventually (eventually_gt_atTop 1)
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [he] with n hn
    have h₀ := zero_lt_one.trans hn
    have h₁ := log_pos hn
    exact fun h => absurd h (by positivity)
  have ho := isLittleO_log_rpow_rpow_atTop (1 + t.val / 2 - (1 + z.val / 2)) ha
  refine (ho.tendsto_div_nhds_zero.comp hs.exposure).congr' ?_
  filter_upwards [he] with n hn
  have h₀ := zero_lt_one.trans hn
  have h₁ := log_pos hn
  rw [Function.comp_apply, mul_div_mul_comm, ← rpow_sub h₀, ← rpow_sub h₁,
    show δ - (1 + t.val / 2) - (δ - (1 + z.val / 2)) = -(t.val / 2 - z.val / 2) by ring,
    rpow_neg h₀.le, div_eq_inv_mul]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
