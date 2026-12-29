/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RuleEnvelope

/-! # Learning by any sequence of randomized decisions

At a positive atom, learning requires taking the costly action
with high probability at the endpoint and having negligible
priced use under the cost-weighted alternative measure.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] (P : ∀ n, LawFamily W (Y n))
    (π : Measure W) [IsProbabilityMeasure π] {C : ℕ → ℝ}
variable (d : ∀ n, Y n → ProbDist Bool ℝ)

theorem uptake_of_learning (hp : 0 < π.real {D.endpoint})
    (hr : Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1) := by
  have hh := squeeze_zero (fun n => D.missedEndpoint_nonneg (P n) π (d n))
    (fun n => D.missedEndpoint_le (P n) π (d n) (C n)) hr
  let A := π.real {D.endpoint} * D.safe D.endpoint
  have ha : 0 < A := mul_pos hp D.safe_pos
  have he := (hh.div_const A).const_sub 1
  rw [zero_div, sub_zero] at he
  exact he.congr fun n => by
    rw [missedEndpoint, mul_div_cancel_left₀ _ ha.ne', sub_sub_cancel]

theorem weightedUse_of_learning (hc : Tendsto C atTop atTop)
    (hr : Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => C n * D.weightedUse (P n) π (d n)) atTop (𝓝 0) := by
  have he := (hr.add (D.blindTail_limit π (hc.atTop_div_const (by norm_num :
    (0 : ℝ) < 2)))).const_mul 2
  rw [add_zero, mul_zero] at he
  exact squeeze_zero' ((hc.eventually (eventually_ge_atTop 0)).mono fun n hn =>
    mul_nonneg hn (D.weightedUse_nonneg _ _ _))
    (.of_forall fun n => D.weightedUse_bound (P n) π (d n) (C n)) he

theorem rule_learns_iff (hc : Tendsto C atTop atTop) (hp : 0 < π.real {D.endpoint}) :
    Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1) ∧
      Tendsto (fun n => C n * D.weightedUse (P n) π (d n)) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨D.uptake_of_learning P π d hp h, D.weightedUse_of_learning P π d hc h⟩, ?_⟩
  rintro ⟨ha, hb⟩
  have hh := ((ha.const_sub 1).const_mul (π.real {D.endpoint} * D.safe D.endpoint))
  have ht := (hh.add hb).add (D.blindTail_limit π hc)
  rw [sub_self, mul_zero, add_zero, add_zero] at ht
  exact squeeze_zero (fun _ => D.ruleRisk_nonneg _ _ _ _) (fun n => D.rule_upper _ _ _ _) ht

end PricedChoice

end Rati.SLT.LawFamily
