/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OptimalRateBounds
import RatiSLT.SpikePosterior
import RatiSLT.BoundaryIncrement

/-! # The subcritical Bayes regret rate

At a positive endpoint atom it suffices that the prior tail
where the cheap action loses, with the price halved, is
negligible at the predicted rate.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W)
    {C : ℕ → ℝ} {r L s : ℝ}
open Real (rpow_nonneg rpow_pos_of_pos zero_rpow div_rpow exp_le_one_iff)
open Asymptotics ConfidenceRadius
variable {π : Measure W} [IsProbabilityMeasure π] {l m : ℝ} {T : ℕ → ℝ}
    (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop) (hl : 0 < l)
    (hs : Tendsto (priced C T l m) atTop (𝓝 0))
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (he : ∀ c > (0 : ℝ), ConfidenceScale P D.endpoint K
      (fun n => c * budget C T l m n) (resolution T (budget C T l m) c))


include ht hc hl hs hv he

theorem optimal_rate (hp : 0 < π.real {D.endpoint})
    (hsmall : (fun n => D.blindTail π (C n / 2)) =o[atTop] rate C T l m) :
    (fun n => (P n).optimalRisk π (D.regret (C n))) =Θ[atTop] rate C T l m := by
  obtain ⟨a, ha, h₁⟩ := D.optimal_rate_lower ht hc hl hs hv he hp
  obtain ⟨b, _, h₂⟩ := D.optimal_rate_upper ht hc hl hs hv he
  refine Spike.order_of_bounds (b := b + a / 2) (half_pos ha) (rate_pos ht hc hs) ?_
  filter_upwards [h₁, h₂, hsmall.def (half_pos ha), rate_pos ht hc hs,
    hc.eventually (eventually_ge_atTop 0)] with n hn hm hk hr hc'
  have hh := D.blindTail_antitone π (half_le_self hc')
  rw [Real.norm_of_nonneg (D.blindTail_nonneg _ _), Real.norm_of_nonneg hr.le] at hk
  constructor <;> linarith only [hn, hm, hh, hk]

end PricedChoice

end Rati.SLT.LawFamily
