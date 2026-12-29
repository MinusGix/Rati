/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerPrices

/-! # How fast may the price change?

The strict exponent boundary applies both to a polynomial price
under polynomial information growth and a logarithmic price at
critical signal decay.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
open Asymptotics SignPrediction
variable {α β : ℝ} {C : ℕ → ℝ}
variable {δ γ p : ℝ} {F : ℕ → ℝ}

theorem rpow_price_test (h : Tendsto F atTop atTop) (p δ : ℝ) :
    Tendsto (fun n => (F n) ^ δ * (F n) ^ (-p)) atTop (𝓝 0) ↔ δ < p := by
  have he : (fun n => (F n) ^ δ * (F n) ^ (-p)) =ᶠ[atTop] fun n => (F n) ^ (δ - p) := by
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
    rw [sub_eq_add_neg, rpow_add hi]
  rw [tendsto_congr' he]
  constructor
  · intro ht
    by_contra! hn
    obtain ⟨i, hi, hh⟩ := ((h.eventually (eventually_ge_atTop 1)).and
      (ht.eventually (gt_mem_nhds zero_lt_one))).exists
    exact (not_lt_of_ge (one_le_rpow hi (sub_nonneg.mpr hn))) hh
  intro hl
  rw [show δ - p = -(p - δ) by ring]
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hl)).comp h

theorem rpow_price_critical (hd : 0 < δ) :
    ¬ Tendsto (fun n : ℕ => (n : ℝ) ^ δ * precisionRate 0 n) atTop (𝓝 0) := by
  have ht : Tendsto (fun i : ℕ => (i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := ht.eventually (isLittleO_log_rpow_atTop (mul_pos two_pos hd) |>.bound one_pos)
  have hp := (precisionRate_small 0)
  intro h
  obtain ⟨n, ⟨hn, hu⟩, hc⟩ := ((hl.and hp).and
    (h.eventually (gt_mem_nhds zero_lt_one))).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (2 * δ)),
    one_mul, mul_comm 2, Real.rpow_mul (by positivity : 0 ≤ (n : ℝ)), rpow_two] at hn
  have hh := (le_abs_self (Real.log n)).trans hn
  have hs : 0 < √(Real.log n) := by
    have he := hu.1
    rwa [precisionRate_critical, inv_pos] at he
  rw [precisionRate_critical, ← div_eq_mul_inv, div_lt_one hs] at hc
  exact (not_lt_of_ge (sqrt_le_iff.mpr ⟨by positivity, hh⟩)) hc

theorem PowerPanels.polynomial_price (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hd : 0 < δ) :
    Tendsto (fun n => relative S n ((n : ℝ) ^ δ)) atTop (𝓝 0) ↔
      4 * α + 2 * δ < 1 + β := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  rw [h.expensive hm ht]
  rcases lt_trichotomy 0 (1 + β - 4 * α) with hg | hg | hg
  · simp only [precisionRate_growing hg]
    rw [rpow_price_test tendsto_natCast_atTop_atTop]
    constructor <;> intro hh <;> linarith
  · rw [← hg]
    exact iff_of_false (rpow_price_critical hd) (by linarith)
  simp only [precisionRate_finite hg, mul_one]
  exact iff_of_false (not_tendsto_nhds_of_tendsto_atTop ht _) (by linarith)

theorem PowerPanels.log_price (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (he : 4 * α = 1 + β) (hd : 0 < δ) :
    Tendsto (fun n => relative S n ((Real.log n) ^ δ)) atTop (𝓝 0) ↔ δ < 1 / 2 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun n : ℕ => (Real.log n) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp ht
  rw [h.expensive hm hu, he, sub_self, ← rpow_price_test ht (1 / 2) δ]
  refine tendsto_congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
  rw [precisionRate_critical, sqrt_eq_rpow, rpow_neg hn]

end Rati.SLT.DiscountProbe.FreshPanel
