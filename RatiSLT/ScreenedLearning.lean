/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriceScreen
import RatiSLT.WeightedPrice

/-! # Preserving learning while controlling another prior

If screening almost never intervenes at the endpoint, it
preserves learning under the target prior. The price under
the screening prior is bounded by the cutoff plus an error
tending to zero.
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

theorem screened_rare (he : EndpointScale P D.endpoint K T) (hp : 0 < π.real {D.endpoint})
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hl : 0 < l) (hc : Tendsto C atTop atTop) (hB : ∀ᶠ n in atTop, 0 < B n)
    (hr : Tendsto (fun n => C n * laplaceScale l m (T n) / B n) atTop (𝓝 0)) :
    Tendsto (fun n => ((P n).law D.endpoint).chance
      (fun y => B n ≤ D.posteriorCost P π C n y)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hb => .of_forall fun n =>
    hb.trans_le (((P n).law D.endpoint).chance_nonneg _), fun ε hε => ?_⟩
  obtain ⟨a, ha, hu⟩ := (D.price_scale he hp hv hl hc).upper _ (half_pos hε)
  have ht := hr.const_mul a
  rw [mul_zero] at ht
  filter_upwards [hu, ht.eventually (gt_mem_nhds zero_lt_one), hB] with n hn hh hb
  rw [← mul_div_assoc, div_lt_one hb] at hh
  exact ((((P n).law D.endpoint).chance_mono (fun _ hy => hh.le.trans hy)).trans hn).trans_lt
    (half_lt_self hε)

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]
    [IsProbabilityMeasure π] in
theorem screened_reliable (ha : Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1))
    (hr : Tendsto (fun n => ((P n).law D.endpoint).chance
      (fun y => B n ≤ D.posteriorCost P π C n y)) atTop (𝓝 0)) :
    Tendsto (fun n => (P n).uptake (D.screened (P n) π (d n) (C n) (B n)) D.endpoint)
      atTop (𝓝 1) := by
  have ht := ha.sub hr
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht ha
    (fun n => D.screened_retains _ _ _ _ _ _) (fun n => D.screened_uptake _ _ _ _ _ _)

omit [IsProbabilityMeasure π] in
theorem screened_learns (hc : Tendsto C atTop atTop) (hp : 0 < ν.real {D.endpoint})
    (hd : Tendsto (fun n => D.ruleRisk (P n) ν (d n) (C n)) atTop (𝓝 0))
    (hr : Tendsto (fun n => ((P n).law D.endpoint).chance
      (fun y => B n ≤ D.posteriorCost P π C n y)) atTop (𝓝 0)) :
    Tendsto (fun n => D.ruleRisk (P n) ν (D.screened (P n) π (d n) (C n) (B n)) (C n))
      atTop (𝓝 0) := by
  obtain ⟨ha, hb⟩ := (D.rule_learns_iff P ν d hc hp).mp hd
  rw [D.rule_learns_iff _ _ _ hc hp]
  refine ⟨D.screened_reliable ha hr, squeeze_zero' ?_ ?_ hb⟩
  · filter_upwards [hc.eventually (eventually_ge_atTop 0)] with n hn
    exact mul_nonneg hn (D.weightedUse_nonneg _ _ _)
  filter_upwards [hc.eventually (eventually_ge_atTop 0)] with n hn
  exact mul_le_mul_of_nonneg_left (D.screened_mono _ _ _ _ _ _) hn

theorem risk_overhead (π : Measure W) [IsProbabilityMeasure π] (hc : Tendsto C atTop atTop)
    (ha : Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1)) :
    Tendsto (fun n => D.missedEndpoint (P n) π (d n) + D.blindTail π (C n))
      atTop (𝓝 0) := by
  simpa only [missedEndpoint, sub_self, mul_zero, add_zero] using
    ((ha.const_sub 1).const_mul (π.real {D.endpoint} * D.safe D.endpoint)).add
      (D.blindTail_limit π hc)

end PricedChoice

end Rati.SLT.LawFamily
