/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorThresholds
import RatiSLT.CountableRules

/-! # Even the exact atom mass cannot rescue a countable menu

When the price ratio does not vanish, there is a single
fixed prior on which every rule in a proposed list fails.
The list can depend on the prescribed mass of the atom.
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
open Real (rpow_pos_of_pos)

omit [OpensMeasurableSpace W] [CompactSpace W] in
theorem prior_at_mass (hf : D.PowerFloor K r) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ProbabilityMeasure W, (ρ : Measure W).real {D.endpoint} = s := by
  obtain ⟨b, hb, h⟩ := hf
  obtain ⟨t, ht, w, _, hw⟩ := ((eventually_mem_nhdsWithin).and h).exists
  have hw' := (mul_pos hb (rpow_pos_of_pos (show 0 < t from ht) _)).trans_le hw
  have hn : w ≠ D.endpoint := fun e => by simp [e] at hw'
  obtain ⟨ρ, he, _⟩ := countable_challenges (y := fun _ => w) hs (fun _ => hn)
  exact ⟨ρ, he⟩

theorem menu_obstruction (ht : Tendsto T atTop atTop)
    (hj : LocallyContiguous P D.endpoint K T)
    (hf : D.PowerFloor K r) (hr : 0 < r) (hc : Tendsto C atTop atTop)
    (hh : ¬ Tendsto (fun n => C n / T n ^ r) atTop (𝓝 0)) (hs : s ∈ Ioo (0 : ℝ) 1)
    (q : ℕ → ∀ n, Y n → ProbDist Bool ℝ) :
    ∃ ρ : ProbabilityMeasure W, (ρ : Measure W).real {D.endpoint} = s ∧
      ∀ j, ¬ D.LearnsAt P (q j) C ρ := by
  let S := {ρ : ProbabilityMeasure W | (ρ : Measure W).real {D.endpoint} = s}
  have hS (ρ : ℕ → ProbabilityMeasure W) (hρ : ∀ j, ρ j ∈ S) : geometricMixture ρ ∈ S :=
    geometric_event ρ (measurableSet_singleton _) hρ
  by_contra! h
  obtain ⟨j, hj'⟩ := (D.countable_menu P C hS q).mp h
  obtain ⟨ρ, hρ⟩ := D.prior_at_mass hf hs
  have hp : 0 < (ρ : Measure W).real {D.endpoint} := hρ.symm ▸ hs.1
  have hu := D.uptake_of_learning P (ρ : Measure W) (q j) hp (hj' ρ hρ)
  apply hh
  apply D.price_of_bounded_expense ht hj hf hr hc hu
  by_contra hn
  obtain ⟨σ, he, u, h₁, h₂⟩ := D.expense_obstruction hc hn hs
  exact not_tendsto_nhds_of_tendsto_atTop h₂ _
    ((show Tendsto _ _ _ from hj' σ he).comp h₁)

end PricedChoice

end Rati.SLT.LawFamily
