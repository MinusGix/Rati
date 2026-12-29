/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TiltLearning

/-! # Upper bounds at and below the critical price

If the costly loss is bounded by a power of the discrepancy,
a bounded price ratio suffices for every individual prior.
A vanishing ratio gives a single rule independent of the prior.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}
variable {T a : ℕ → ℝ} {K : W → ℝ} {r L : ℝ}
open Real (exp exp_pos exp_le_one_iff sqrt sqrt_pos sq_sqrt)
open Real (rpow_nonneg rpow_pos_of_pos zero_rpow)
variable (he : EndpointScale P D.endpoint K T) (hr : 0 < r) (hL : 0 < L)
    (hD : ∀ w, D.costly w ≤ L * K w ^ r) (hc : Tendsto C atTop atTop)
include he hr hL hD hc

omit [CompactSpace W] [OpensMeasurableSpace W] [MeasurableSingletonClass W] in
theorem dampedCost_upper :
    ∀ᶠ n in atTop, ∀ w, D.dampedCost C T K (2 * r) n w ≤
      C n / T n ^ r * L * exp (-(r * T n * K w)) := by
  filter_upwards [hc.eventually (eventually_ge_atTop 0),
    he.grows.eventually (eventually_gt_atTop 0)] with n hn ht w
  rw [dampedCost, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (power_damping hr hL.le ht
    (he.nonneg w) (hD w)) hn).trans_eq ?_
  ring

omit [CompactSpace W] [OpensMeasurableSpace W] [MeasurableSingletonClass W] in
theorem dampedCost_bound :
    ∀ᶠ n in atTop, ∀ w, D.dampedCost C T K (2 * r) n w ≤ C n / T n ^ r * L := by
  filter_upwards [D.dampedCost_upper he hr hL hD hc,
    hc.eventually (eventually_ge_atTop 0), he.grows.eventually (eventually_gt_atTop 0)]
    with n hn h₁ h₂ w
  exact (hn w).trans (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (mul_nonneg hr.le h₂.le) (he.nonneg w)))))

theorem optimal_of_bounded_power
    (hb : IsBoundedUnder (· ≤ ·) atTop (fun n => C n / T n ^ r)) :
    ∀ ρ : ProbabilityMeasure W,
      Tendsto (fun n => (P n).optimalRisk (ρ : Measure W) (D.regret (C n))) atTop (𝓝 0) := by
  intro ρ
  obtain ⟨B, hh⟩ := hb
  change ∀ᶠ n in atTop, C n / T n ^ r ≤ B at hh
  have hp := hc.eventually (eventually_ge_atTop 0)
  have hu := D.dampedCost_upper he hr hL hD hc
  have hl (w : W) :
      Tendsto (fun n => D.dampedCost C T K (2 * r) n w) atTop (𝓝 0) := by
    rcases (he.nonneg w).eq_or_lt with hz|hz
    · have hz' := hD w
      rw [← hz, zero_rpow hr.ne', mul_zero] at hz'
      simp only [dampedCost, le_antisymm hz' (D.costly_nonneg w), mul_zero, zero_mul]
      exact tendsto_const_nhds
    have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((he.grows.const_mul_atTop hr).atTop_mul_const hz))).const_mul (B * L)
    rw [mul_zero] at h
    refine squeeze_zero' (hp.mono fun n hn => D.dampedCost_nonneg hn w) ?_ h
    filter_upwards [hu, hh] with n hn h₁
    exact (hn w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁ hL.le) (exp_pos _).le)
  apply D.optimal_of_laplace he (mul_pos zero_lt_two hr) hc
  have h := tendsto_integral_filter_of_dominated_convergence (μ := (ρ : Measure W))
    (F := D.dampedCost C T K (2 * r)) (f := fun _ => 0) (fun _ => B * L)
    ((he.grows.eventually (eventually_ge_atTop 0)).mono fun n hn =>
      (D.dampedCost_integrable _ he.measurable he.nonneg (by positivity) hn).aestronglyMeasurable)
    (by
      filter_upwards [D.dampedCost_bound he hr hL hD hc, hp, hh] with n hn h₀ h₁
      exact .of_forall fun w => (Real.norm_of_nonneg (D.dampedCost_nonneg h₀ w)).trans_le
        ((hn w).trans (mul_le_mul_of_nonneg_right h₁ hL.le)))
    (integrable_const _) (.of_forall hl)
  rw [integral_zero] at h
  exact h

theorem common_of_small_power (ht : Tendsto (fun n => C n / T n ^ r) atTop (𝓝 0)) :
    D.CommonRule P C := by
  let z := fun n => C n / T n ^ r * L
  have hz : Tendsto z atTop (𝓝 0) := by simpa only [zero_mul] using ht.mul_const L
  have h₀ : ∀ᶠ n in atTop, 0 < z n := by
    filter_upwards [hc.eventually (eventually_gt_atTop 0),
      he.grows.eventually (eventually_gt_atTop 0)] with n hn h
    unfold z
    positivity
  have ha : Tendsto (fun n => sqrt (z n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hz.sqrt
  obtain ⟨d, hd⟩ := D.rules_of_laplace he (mul_pos zero_lt_two hr) hc
    (h₀.mono fun _ hn => sqrt_pos.mpr hn) ha
  refine ⟨d, fun ρ => hd (ρ : Measure W) (squeeze_zero' ?_ ?_ ha)⟩
  · filter_upwards [hc.eventually (eventually_ge_atTop 0)] with n hn
    exact div_nonneg (integral_nonneg (D.dampedCost_nonneg hn)) (Real.sqrt_nonneg _)
  filter_upwards [D.dampedCost_bound he hr hL hD hc, h₀,
    he.grows.eventually (eventually_ge_atTop 0)] with n hn hh ht'
  rw [div_le_iff₀ (sqrt_pos.mpr hh), ← sq, sq_sqrt hh.le]
  refine (integral_mono
    (D.dampedCost_integrable (ρ : Measure W) he.measurable he.nonneg (by positivity) ht')
    (integrable_const (z n)) hn).trans_eq ?_
  simp

end PricedChoice

end Rati.SLT.LawFamily
