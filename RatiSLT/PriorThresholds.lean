/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PowerFloor

/-! # Two thresholds for learning under all priors

At the boundary every fixed prior can learn by optimizing
for that prior. One single rule that works separately for
each prior exists precisely below the boundary.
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
variable (he : EndpointScale P D.endpoint K T) (hr : 0 < r)
    (hf : D.PowerFloor K r) (hL : 0 < L) (hD : ∀ w, D.costly w ≤ L * K w ^ r)
    (hc : Tendsto C atTop atTop)
include he hr hf hL hD hc

theorem individual_power_iff :
    (∀ ρ : ProbabilityMeasure W, Tendsto (fun n =>
      (P n).optimalRisk (ρ : Measure W) (D.regret (C n))) atTop (𝓝 0)) ↔
    IsBoundedUnder (· ≤ ·) atTop (fun n => C n / T n ^ r) := by
  refine ⟨fun h => ?_, D.optimal_of_bounded_power he hr hL hD hc⟩
  by_contra hn
  obtain ⟨ρ, _, u, hu, ht⟩ := D.counterprior hc
    (D.nearby_of_unbounded_price he hf hc hn)
    (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  exact (mul_pos (by norm_num : (0 : ℝ) < 1/2) D.safe_pos).ne
    (tendsto_nhds_unique ((h ρ).comp hu) ht)

theorem common_power_iff (hj : LocallyContiguous P D.endpoint K T) :
    D.CommonRule P C ↔ Tendsto (fun n => C n / T n ^ r) atTop (𝓝 0) := by
  refine ⟨?_, D.common_of_small_power he hr hL hD hc⟩
  rintro ⟨q, hq⟩
  obtain ⟨hu, _, hb⟩ := (D.universal_iff hc).mp hq
  exact D.price_of_bounded_expense he.grows hj hf hr hc hu hb

end PricedChoice

end Rati.SLT.LawFamily
