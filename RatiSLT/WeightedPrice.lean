/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointQuantiles
import RatiSLT.CostlyPosterior
import Rati.Learning.ClippedScale

/-! # Sharp price thresholds from a cost-weighted learning coefficient

At a positive atom and growing price, the scale controlling
integrated Bayes regret is the price times the weighted
sublevel volume at the experimental resolution. The logarithmic
power matters even for a price at the critical polynomial order.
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
variable {K : W → ℝ} {l m : ℝ} {T : ℕ → ℝ}
    (he : EndpointScale P D.endpoint K T) (hp : 0 < π.real {D.endpoint})
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m) (hl : 0 < l)
    (hc : Tendsto C atTop atTop)
include he hp hv hl hc

theorem price_scale :
    ProbDist.QuantileScale (fun n => (P n).law D.endpoint) (D.posteriorCost P π C)
      (fun n => C n * laplaceScale l m (T n)) :=
  (he.posterior_scale (.of_continuous D.costly_continuous) D.costly_nonneg hv hp hl).mul
    (hc.eventually (eventually_gt_atTop 0))

theorem price_small_values :
    ProbDist.SmallValues (fun n => (P n).law D.endpoint) (D.posteriorCost P π C)
      (fun n => C n * laplaceScale l m (T n)) :=
  (he.posterior_small_values (.of_continuous D.costly_continuous) D.costly_nonneg hv hp hl).mul
    (hc.eventually (eventually_gt_atTop 0))

theorem weighted_learning :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n))) atTop (𝓝 0) ↔
      Tendsto (fun n => C n * laplaceScale l m (T n)) atTop (𝓝 0) := by
  have hh := D.scaled_limit_iff P π hc hp 0
  rw [mul_zero] at hh
  exact hh.trans ((D.price_scale he hp hv hl hc).clipped_zero
    (D.posteriorCost_nonneg P π hc) D.safe_pos)

theorem weighted_ceiling :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n))) atTop
      (𝓝 (π.real {D.endpoint} * D.safe D.endpoint)) ↔
      Tendsto (fun n => C n * laplaceScale l m (T n)) atTop atTop :=
  (D.scaled_limit_iff P π hc hp _).trans ((D.price_scale he hp hv hl hc).clipped_cap
    (D.price_small_values he hp hv hl hc) (D.posteriorCost_nonneg P π hc) D.safe_pos)

theorem weighted_interior {b B : ℝ} (hb : 0 < b) (hB : 0 < B) :
    ∃ d > (0 : ℝ), ∀ᶠ n in atTop, C n * laplaceScale l m (T n) ∈ Icc b B →
      (P n).optimalRisk π (D.regret (C n)) ∈
        Icc d (π.real {D.endpoint} * D.safe D.endpoint - d) := by
  obtain ⟨a, ha, hl'⟩ := (D.price_scale he hp hv hl hc).clipped_lower
    (D.posteriorCost_nonneg P π hc) D.safe_pos hb
  obtain ⟨c, h₀, hu⟩ := (D.price_small_values he hp hv hl hc).clipped_upper D.safe_pos hB
  let d := π.real {D.endpoint} * min a c / 2
  have hd : 0 < d := half_pos (mul_pos hp (lt_min ha h₀))
  have ht := D.endpoint_approximation P π hc
  refine ⟨d, hd, ?_⟩
  filter_upwards [hl', hu, ht.eventually (Ioo_mem_nhds (neg_neg_of_pos hd) hd)]
    with n hn hn' he hr
  have hh : min a c ≤ D.endpointRisk (P n) π (C n) := (min_le_left _ _).trans (hn hr.1)
  have hv' : D.endpointRisk (P n) π (C n) ≤ D.safe D.endpoint - min a c :=
    (hn' hr.2).trans (sub_le_sub_left (min_le_right _ _) _)
  have hd' : 2 * d = π.real {D.endpoint} * min a c := by unfold d; ring
  exact ⟨by linarith only [hd', he.1, mul_le_mul_of_nonneg_left hh hp.le],
    by linarith only [hd', he.2, mul_le_mul_of_nonneg_left hv' hp.le]⟩

end PricedChoice

end Rati.SLT.LawFamily
