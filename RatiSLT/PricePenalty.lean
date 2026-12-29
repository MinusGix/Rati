/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WeightedUse
import RatiSLT.RuleLearning

/-! # A sharp obstruction to using one rule under several priors

Reliable use at the endpoint forces regret on each alternative
prior to outrun the priced local volume whenever that scale is
bounded away from zero. More generally an allowed risk budget
must dominate that scale by a diverging factor.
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
    (ht : Tendsto T atTop atTop) (hk : Measurable K)
    (he : LocallyContiguous P D.endpoint K T)
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (hl : 0 < l) (hc : Tendsto C atTop atTop)
    (hu : Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1))
include ht hk he hv hl hc hu

theorem price_penalty (M : ℝ) :
    ∀ᶠ n in atTop, M * (C n * laplaceScale l m (T n)) ≤
      D.ruleRisk (P n) π (d n) (C n) + D.blindTail π (C n / 2) := by
  have h := he.weighted_use ht hk (.of_continuous D.costly_continuous) hv hl hu
  filter_upwards [ht.eventually laplaceScale_eventually_pos,
    h.eventually (eventually_ge_atTop (2 * M)), hc.eventually (eventually_ge_atTop 0)]
    with n hp hn hc'
  have hh : 2 * M * laplaceScale l m (T n) ≤ D.weightedUse (P n) π (d n) :=
    (le_div_iff₀ hp).mp hn
  linarith only [mul_le_mul_of_nonneg_left hh hc', D.weightedUse_bound (P n) π (d n) (C n)]

theorem risk_budget_necessary (hb : 0 < b) (hB : ∀ᶠ n in atTop, b ≤ B n)
    (hr : ∀ᶠ n in atTop, D.ruleRisk (P n) π (d n) (C n) ≤ B n) :
    Tendsto (fun n => C n * laplaceScale l m (T n) / B n) atTop (𝓝 0) := by
  have ha := D.blindTail_limit π (hc.atTop_div_const zero_lt_two)
  refine tendsto_order.mpr ⟨fun z hz => ?_, fun ε hε => ?_⟩
  · filter_upwards [ht.eventually laplaceScale_eventually_pos, hB,
      hc.eventually (eventually_ge_atTop 0)] with n hn h₁ h₂
    exact hz.trans_le (div_nonneg (mul_nonneg h₂ hn.le) (hb.le.trans h₁))
  filter_upwards [D.price_penalty ht hk he hv hl hc hu (2 / ε), hB, hr,
    ha.eventually (gt_mem_nhds hb)] with n hn h₁ h₂ h₃
  rw [div_lt_iff₀ (hb.trans_le h₁)]
  rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hn
  linarith only [hn, mul_le_mul_of_nonneg_right h₂ hε.le,
    mul_lt_mul_of_pos_right (h₃.trans_le h₁) hε]

theorem risk_over_scale (hb : 0 < b)
    (hs : ∀ᶠ n in atTop, b ≤ C n * laplaceScale l m (T n)) :
    Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n) /
      (C n * laplaceScale l m (T n))) atTop atTop := by
  have ha := D.blindTail_limit π (hc.atTop_div_const zero_lt_two)
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [D.price_penalty ht hk he hv hl hc hu (M + 1), hs,
    ha.eventually (gt_mem_nhds hb)] with n hn h₁ h₂
  rw [le_div_iff₀ (hb.trans_le h₁)]
  linarith only [hn, h₁, h₂]

end PricedChoice

end Rati.SLT.LawFamily
