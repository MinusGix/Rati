/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskBudget

/-! # Abstention when the priced volume diverges

A bounded regret guarantee forces the costly action to
disappear even at the endpoint. This gives a lower bound
on the risk at every other prior with the same endpoint.
Only the local closeness part of endpoint resolution is used.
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
open SingularLearningTheory

variable {T B : ℕ → ℝ} {K : W → ℝ} {l m b : ℝ} {d : ∀ n, Y n → ProbDist Bool ℝ}
    {ν : Measure W} [IsProbabilityMeasure ν]

omit [MeasurableSingletonClass W] in
theorem use_floor (he : EndpointScale P D.endpoint K T)
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a > (0 : ℝ), ∀ᶠ n in atTop, ∀ q : Y n → ProbDist Bool ℝ,
      ε ≤ (P n).uptake q D.endpoint →
      a * laplaceScale l m (T n) ≤ D.weightedUse (P n) π q := by
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := π)
  obtain ⟨c, hc, hh⟩ := he.close _ (half_pos hε)
  obtain ⟨b, hb, hu⟩ := rescaled_volume_lower hv hc
  refine ⟨b * (ε / 2), by positivity, ?_⟩
  filter_upwards [hh, he.grows.eventually hu] with n hn h q hq
  have hf : Integrable ((P n).uptake q) (weightedPrior π D.costly) :=
    (P n).integrable_law_expect _ (fun y => q y true)
  have hl (w) (hw : K w ≤ (c * T n)⁻¹) : ε / 2 ≤ (P n).uptake q w := by
    have h' : (P n).uptake q D.endpoint - (P n).uptake q w ≤ ε / 2 :=
      (le_abs_self _).trans ((abs_expect_sub_le_tvDist _ _ (fun y => q y true)
        (fun y => (q y).nonneg _) (fun y => (q y).le_one _)).trans (hn w hw))
    linarith only [hq, h']
  have hr := setIntegral_mono_on (integrable_const _) hf.integrableOn
    (measurableSet_le he.measurable measurable_const) hl
  rw [setIntegral_const, smul_eq_mul] at hr
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h (half_pos hε).le).trans (hr.trans
    (integral_mono_measure Measure.restrict_le_self
      (.of_forall fun w => ((P n).uptake_mem q w).1) hf))

theorem abstain_of_bounded (he : EndpointScale P D.endpoint K T)
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hc : Tendsto C atTop atTop)
    (hs : Tendsto (fun n => C n * laplaceScale l m (T n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, D.ruleRisk (P n) π (d n) (C n) ≤ b) :
    Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun n =>
    hb.trans_le ((P n).uptake_mem _ _).1, fun ε hε => ?_⟩
  obtain ⟨a, ha, hh⟩ := D.use_floor he hv hε
  have ht := D.blindTail_limit π (hc.atTop_div_const zero_lt_two)
  filter_upwards [hh, hr, ht.eventually (gt_mem_nhds zero_lt_one),
    hc.eventually (eventually_gt_atTop 0),
    (hs.const_mul_atTop ha).eventually (eventually_gt_atTop (2 * (b + 1)))]
    with n hn h h' h₀ h₁
  by_contra! hq
  linarith only [h, h', h₁, D.weightedUse_bound (P n) π (d n) (C n),
    mul_le_mul_of_nonneg_left (hn _ hq) h₀.le]

theorem regret_of_abstention (ν : Measure W) [IsProbabilityMeasure ν]
    (ha : Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 0))
    (hb : b < ν.real {D.endpoint} * D.safe D.endpoint) :
    ∀ᶠ n in atTop, b < D.ruleRisk (P n) ν (d n) (C n) := by
  have he := (ha.const_sub 1).const_mul (ν.real {D.endpoint} * D.safe D.endpoint)
  rw [sub_zero, mul_one] at he
  filter_upwards [he.eventually (lt_mem_nhds hb)] with n hn
  exact hn.trans_le (D.missedEndpoint_le _ _ _ _)

end PricedChoice

end Rati.SLT.LawFamily
