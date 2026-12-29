/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CautiousRisk
import RatiSLTExamples.ReflectedPrice

/-! # A necessary condition for losing all relative value at high prices

A small chance of taking the expensive action can still help when
the error in the payoff gap stays bounded. This includes prices
right on the boundary of consistency.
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
open Asymptotics Panels Real Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}

theorem baseline_limit (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => baseline (C n)) atTop (𝓝 4) := by
  have hh := (tendsto_const_nhds (x := (4 : ℝ))).div
    (hc.inv_tendsto_atTop.const_add 1) (by norm_num)
  rw [add_zero, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
  change 4 / (1 + (C n)⁻¹) = baseline (C n)
  rw [baseline]
  field_simp
  ring

theorem full_risk_iff (S : Schedule) (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 1) ↔
    Tendsto (fun n => risk S n (C n)) atTop (𝓝 4) := by
  constructor
  · intro hh
    have ht := hh.mul (baseline_limit hc)
    rw [one_mul] at ht
    refine ht.congr' ?_
    filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ (baseline_pos hn).ne'
  intro hh
  have ht := hh.div (baseline_limit hc) (by norm_num)
  rwa [div_self (by norm_num : (4 : ℝ) ≠ 0)] at ht

theorem full_requires_gap (hc : Tendsto C atTop atTop)
    (hr : Tendsto (fun n => relative S n (C n)) atTop (𝓝 1)) :
    Tendsto (fun n => S.modulus n (gap (C n))) atTop atTop := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  refine error_diverges_of_full_risk (U := fun n => utility (C n)) (P := S.pooledFamily)
    (fun n => bounded_regret (utility_continuous _)) (by norm_num : (0 : ℝ) < 4) ?_ ?_
    ((full_risk_iff S hc).mp hr)
  · filter_upwards [hc.eventually (eventually_gt_atTop 0)] with n hn μ
    exact (gap_range hn μ).2
  exact .of_forall fun n => S.modulus_estimate n (continuous_gap (C n)) (affine_gap (C n))

theorem gap_spread_bound (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2) :
    ∃ K > (0 : ℝ), ∀ n c, 1 ≤ c →
      S.modulus n (gap c) ≤ K * (c * S.orderScale 2 n) := by
  obtain ⟨a, ha, hu⟩ := h₁
  obtain ⟨b, hb, hv⟩ := h₂
  refine ⟨4 * a + b, by positivity, fun n c hn => ?_⟩
  have hp := zero_lt_one.trans_le hn
  apply (gap_uncertainty S n hp).1.trans
  rw [uncertainty, add_mul]
  have hm := (hu n).trans (mul_le_mul_of_nonneg_left (price_mean_le S n) ha.le)
  apply add_le_add
  · apply (mul_le_mul (by linarith : 2 * (1 + c) ≤ 4 * c) hm
      (S.modulus_nonneg n (continuous_moment 1)) (by positivity)).trans_eq
    ring
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  exact (mul_le_mul (sub_le_self c zero_le_one) (hv n)
    (S.modulus_nonneg _ (continuous_moment _)) hp.le).trans_eq (by ring)

theorem full_requires_spread (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2)
    (hc : Tendsto C atTop atTop)
    (hr : Tendsto (fun n => relative S n (C n)) atTop (𝓝 1)) :
    Tendsto (fun n => C n * S.orderScale 2 n) atTop atTop := by
  obtain ⟨K, hK, hu⟩ := gap_spread_bound h₁ h₂
  have hh := (hc.eventually (eventually_ge_atTop 1)).mono fun n hn => hu n (C n) hn
  have ht := tendsto_atTop_mono' atTop hh (full_requires_gap hc hr)
  simpa only [mul_div_cancel_left₀ _ hK.ne'] using ht.atTop_div_const hK

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
