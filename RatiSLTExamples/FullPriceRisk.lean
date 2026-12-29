/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.RareStakes
import RatiSLTExamples.PriceLimits

/-! # When the records lose all relative value

The gap between the no-data risk and the remaining risk vanishes
at high prices precisely when the price outgrows the precision
of the second moment. The low-price statement follows by symmetry.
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
variable {T : ℝ}

def stakePrice (T : ℝ) := (4 - 2 / T) / (1 + (4 - 2 / T) / T)

theorem stakePrice_limit : Tendsto stakePrice atTop (𝓝 4) := by
  have ht : Tendsto (fun T : ℝ => 4 - 2 / T) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id))
  have hh := ht.div ((ht.div_atTop tendsto_id).const_add 1) (by norm_num)
  unfold stakePrice
  simpa only [Pi.div_def, id_eq, add_zero, div_one] using hh

theorem almost_full_lower (hi : BoundedInfo S) (hm : ∀ i, 2 ≤ S.m i) (hT : 4 ≤ T) :
    ∃ B > (0 : ℝ), ∀ n c, 4 * T ^ 4 ≤ c →
      stakePrice T * (1 - B / (c * S.orderScale 2 n)) ≤ risk S n c := by
  obtain ⟨μ, ν, hh, he⟩ := matched_endpoints hT
  obtain ⟨L, hL, hl⟩ := hh.rare_variation (by decide) hi
    (fun i => (width_le_two _).trans (hm i))
  have ht : 0 < T := by linarith
  have hb : 0 < 4 - 2 / T := sub_pos.mpr ((div_lt_iff₀ ht).mpr (by linarith))
  refine ⟨L * T ^ 3, by positivity, fun n c hc => ?_⟩
  obtain ⟨s, hs, hs', hw, hg⟩ := rare_stakes hT hc
  obtain ⟨ha, hd⟩ := hg μ ν (he c).1 (he c).2
  have hp := (S.pooledFamily n).binary_baseline_lower (bounded_regret (utility_continuous c))
    ht hb (x := path μ (point high) s) (y := path ν (point high) s) ha hd
  have hv := hl n high s hs hs'
  rw [hw, ← mul_div_assoc, ← div_mul_eq_div_div] at hv
  have hr : stakePrice T = T * (4 - 2 / T) / (T + (4 - 2 / T)) := by
    have he' : 1 + (4 - 2 / T) / T = (T + (4 - 2 / T)) / T := by
      rw [add_div, div_self ht.ne']
    rw [stakePrice, he', div_div_eq_mul_div, mul_comm]
  rw [hr]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hv 1) (by positivity)).trans hp

theorem full_of_spread (hi : BoundedInfo S) (hm : ∀ i, 2 ≤ S.m i)
    (hc : Tendsto C atTop atTop)
    (ht : Tendsto (fun n => C n * S.orderScale 2 n) atTop atTop) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 1) := by
  rw [full_risk_iff S hc]
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨T, hT, hh⟩ := ((eventually_ge_atTop (4 : ℝ)).and
      (stakePrice_limit.eventually (lt_mem_nhds hb))).exists
    obtain ⟨B, _, hu⟩ := almost_full_lower hi hm hT
    have hl : Tendsto (fun n => stakePrice T * (1 - B / (C n * S.orderScale 2 n)))
        atTop (𝓝 (stakePrice T)) := by
      simpa only [sub_zero, mul_one] using (tendsto_const_nhds (x := stakePrice T)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := B)).div_atTop ht))
    filter_upwards [hc.eventually (eventually_ge_atTop (4 * T ^ 4)),
      hl.eventually (lt_mem_nhds hh)] with n hn hn'
    exact lt_of_lt_of_le hn' (hu n _ hn)
  filter_upwards [hc.eventually (eventually_gt_atTop 0),
    (baseline_limit hc).eventually (gt_mem_nhds hb)] with n hn hn'
  exact lt_of_le_of_lt (risk_le_baseline S n hn) hn'

theorem expensive_full_iff (hi : BoundedInfo S) (hm : ∀ i, 2 ≤ S.m i)
    (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2) (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 1) ↔
      Tendsto (fun n => C n * S.orderScale 2 n) atTop atTop :=
  ⟨full_requires_spread h₁ h₂ hc, full_of_spread hi hm hc⟩

theorem cheap_full_iff (hi : BoundedInfo S) (hm : ∀ i, 2 ≤ S.m i)
    (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2) (hc : Tendsto C atTop (𝓝[>] 0)) :
    Tendsto (fun n => relative S n (C n)) atTop (𝓝 1) ↔
      Tendsto (fun n => S.orderScale 2 n / C n) atTop atTop := by
  have ht : Tendsto (fun n => (C n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp hc
  have he : (fun n => relative S n (C n)) =ᶠ[atTop] fun n => relative S n (C n)⁻¹ := by
    filter_upwards [hc.eventually self_mem_nhdsWithin] with n hn
    exact reflected_relative S n hn
  rw [tendsto_congr' he, expensive_full_iff hi hm h₁ h₂ ht]
  simp only [div_eq_inv_mul]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
