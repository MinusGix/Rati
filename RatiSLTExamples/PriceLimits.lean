/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UniformPrices

/-! # Which price sequences permit learning?

A small absolute cost can hide the entire original risk.
Normalize first, then compare the price asymmetry with the
precision of the spread measurement.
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

theorem relative_vanishes (hi : BoundedInfo S)
    (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2) (hc : ∀ᶠ n in atTop, 0 < C n) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 0) ↔
      Pooled S 1 ∧ Tendsto (fun n => |C n - (C n)⁻¹| * S.orderScale 2 n) atTop (𝓝 0) := by
  rw [(relative_price_rate hi h₁ h₂ hc).tendsto_zero_iff,
    priceRate_zero_iff (.of_forall fun n => (S.orderScale_pos _ n).le)
      (.of_forall fun n => (S.orderScale_pos _ n).le), Schedule.orderScale_vanishes]

theorem high_price_weight (hc : Tendsto C atTop atTop) :
    (fun n => |C n - (C n)⁻¹|) =Θ[atTop] C := by
  have he := hc.eventually (eventually_ge_atTop 2)
  have hp : ∀ᶠ n in atTop, 0 ≤ C n := he.mono fun n h => le_trans zero_le_two h
  refine theta_bounds (a := 1) (b := 2) (.of_forall fun _ => abs_nonneg _) hp ?_
  filter_upwards [he] with n hn
  have hu := inv_le_one_of_one_le₀ (show 1 ≤ C n by linarith)
  have hl : 0 ≤ (C n)⁻¹ := by have := (show 0 < C n by linarith); positivity
  rw [abs_of_nonneg (by linarith : 0 ≤ C n - (C n)⁻¹)]
  constructor <;> linarith only [hu, hl, hn]

theorem low_price_weight (hc : Tendsto C atTop (𝓝[>] 0)) :
    (fun n => |C n - (C n)⁻¹|) =Θ[atTop] fun n => (C n)⁻¹ := by
  have h : Tendsto (fun n => (C n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hc
  simpa only [inv_inv, abs_sub_comm] using high_price_weight h

theorem high_price_vanishes (hi : BoundedInfo S) (h₁ : OrderPrecision S 1)
    (h₂ : OrderPrecision S 2) (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => C n * S.orderScale 2 n) atTop (𝓝 0) := by
  have hp := hc.eventually (eventually_gt_atTop 0)
  rw [relative_vanishes hi h₁ h₂ hp, ((high_price_weight hc).mul
    (isTheta_refl (S.orderScale 2) atTop)).tendsto_zero_iff]
  refine and_iff_right_of_imp fun h => (Schedule.orderScale_vanishes _ _).mp ?_
  refine squeeze_zero' (.of_forall fun _ => (S.orderScale_pos _ _).le) ?_ h
  filter_upwards [hc.eventually (eventually_ge_atTop 1)] with n hn
  exact (price_mean_le S n).trans (le_mul_of_one_le_left (S.orderScale_pos _ _).le hn)

theorem low_price_vanishes (hi : BoundedInfo S) (h₁ : OrderPrecision S 1)
    (h₂ : OrderPrecision S 2) (hc : Tendsto C atTop (𝓝[>] 0)) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => S.orderScale 2 n / C n) atTop (𝓝 0) := by
  have hp : ∀ᶠ n in atTop, 0 < C n := hc.eventually self_mem_nhdsWithin
  rw [relative_vanishes hi h₁ h₂ hp, ((low_price_weight hc).mul
    (isTheta_refl (S.orderScale 2) atTop)).tendsto_zero_iff]
  simp only [← div_eq_inv_mul]
  refine and_iff_right_of_imp fun h => (Schedule.orderScale_vanishes _ _).mp ?_
  refine squeeze_zero' (.of_forall fun _ => (S.orderScale_pos _ _).le) ?_ h
  filter_upwards [hp, hc.mono_right nhdsWithin_le_nhds |>.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hu
  exact (price_mean_le S n).trans (le_div_self (S.orderScale_pos _ _).le hn hu.le)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
