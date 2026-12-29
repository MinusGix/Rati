/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MenuObstruction

/-! # Learning exactly at the price boundary

Any countable list of priors can agree on a rule. Any
countable list of rules can be defeated by a single prior.
The latter holds at any prescribed nontrivial mass of the
common atom, even with randomized rules.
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

theorem boundary_price (he : EndpointScale P D.endpoint K T)
    (hj : LocallyContiguous P D.endpoint K T)
    (hf : D.PowerFloor K r) (hr : 0 < r) (hL : 0 < L)
    (hD : ∀ w, D.costly w ≤ L * K w ^ r) (hs : s ∈ Ioo (0 : ℝ) 1) :
    let C := fun n => T n ^ r
    (∀ ρ : ℕ → ProbabilityMeasure W, ∃ d, ∀ j, D.LearnsAt P d C (ρ j)) ∧
      ∀ q : ℕ → ∀ n, Y n → ProbDist Bool ℝ, ∃ ρ : ProbabilityMeasure W,
        (ρ : Measure W).real {D.endpoint} = s ∧ ∀ j, ¬ D.LearnsAt P (q j) C ρ := by
  have hc : Tendsto (fun n => T n ^ r) atTop atTop := (tendsto_rpow_atTop hr).comp he.grows
  have h : (fun n => T n ^ r / T n ^ r) =ᶠ[atTop] fun _ => (1 : ℝ) := by
    filter_upwards [he.grows.eventually (eventually_gt_atTop 0)] with n hn
    exact div_self (by positivity)
  have hh : ¬ Tendsto (fun n => T n ^ r / T n ^ r) atTop (𝓝 0) :=
    fun ht => zero_ne_one (tendsto_nhds_unique (ht.congr' h) tendsto_const_nhds)
  refine ⟨(D.countable_priors_iff P _).mpr ?_,
    D.menu_obstruction he.grows hj hf hr hc hh hs⟩
  exact D.optimal_of_bounded_power he hr hL hD hc ⟨1, h.mono fun _ hn => hn.le⟩

end PricedChoice

end Rati.SLT.LawFamily
