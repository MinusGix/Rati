/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BayesConsistency
import RatiSLT.PopulationMean

/-! # Posterior consistency on countably supported priors

For a given prior, only pairs of positive-mass candidates with
different answers must separate. This is a pointwise statement.
No lower bound on the prior masses or the testing rates is needed.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {π : Measure W} [IsProbabilityMeasure π]
    {g : W → ℝ}
variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : ∀ i, LawFamily W (A i)}
    {R : Rule A ℝ}
variable [MeasurableSingletonClass W]

/-- The complement of some countable set has probability zero.
The topological support may be uncountable. -/
def CountablePrior (π : Measure W) : Prop :=
  ∃ s : Set W, s.Countable ∧ ∀ᵐ w ∂π, w ∈ s

omit [IsProbabilityMeasure π] [MeasurableSingletonClass W] in
theorem CountablePrior.atoms (h : CountablePrior π) : ∀ᵐ w ∂π, 0 < π {w} := by
  obtain ⟨s, hs, ha⟩ := h
  have ht : (s ∩ {w | π {w} = 0}).Countable := hs.mono inter_subset_left
  have hn : ∀ᵐ w ∂π, w ∉ s ∩ {w | π {w} = 0} := by
    rw [ae_iff]
    simp only [not_not]
    exact (measure_null_iff_singleton (μ := π) ht).mpr fun _ hw => hw.2
  filter_upwards [ha, hn] with w hw hw'
  exact pos_iff_ne_zero.mpr fun he => hw' ⟨hw, he⟩

theorem countablePrior_iff : CountablePrior π ↔ ∀ᵐ w ∂π, 0 < π {w} :=
  ⟨CountablePrior.atoms, fun h => ⟨{w | 0 < π {w}},
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun _ _ hn => disjoint_singleton.mpr hn), h⟩⟩

/-- On an atomic prior, testing is needed exactly between
positive-mass candidates with different reports. -/
theorem vanishingRisk_iff_atoms (hc : CountablePrior π) (hg : BoundedReport g) :
    VanishingRisk P π g ↔ ∀ w v, 0 < π {w} → 0 < π {v} → g w ≠ g v →
      Tendsto (fun i => 1 - tvDist ((P i).law w) ((P i).law v)) atTop (𝓝 0) := by
  refine ⟨fun h _ _ => h.separates_atoms hg, fun h => ?_⟩
  let T := {w | 0 < π {w}}
  have hs : T.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun _ _ hn => disjoint_singleton.mpr hn)
  have : Countable T := hs.to_subtype
  obtain ⟨w, hw⟩ := hc.atoms.exists
  have : Nonempty T := ⟨⟨w, hw⟩⟩
  have he : Separates (fun i (w : T) => (P i).law w.val) (fun w => g w.val) :=
    fun w v => h w v w.property v.property
  obtain ⟨R, hr⟩ := he.exact
  exact vanishingRisk_of_ae (R := R) hg (hc.atoms.mono fun w hw => hr.consistent ⟨w, hw⟩)

/-- Equal prior weights on two candidates, including the case
when both candidates are the same. -/
def pairPrior (x y : W) : ProbabilityMeasure W :=
  populationMix ⟨Measure.dirac x, inferInstance⟩ ⟨Measure.dirac y, inferInstance⟩
    (u := 1/2) (v := 1/2) (by norm_num) (by norm_num) (by norm_num)

theorem pairPrior_countable (x y : W) : CountablePrior (pairPrior x y : Measure W) := by
  refine ⟨{x, y}, by simp, ?_⟩
  rw [ae_iff]
  simp [pairPrior, populationMix]

theorem pairPrior_atoms (x y : W) :
    0 < (pairPrior x y : Measure W) {x} ∧ 0 < (pairPrior x y : Measure W) {y} := by
  simp [pairPrior, populationMix]

theorem atomic_iff_separates (hg : BoundedReport g) :
    (∀ π : Measure W, IsProbabilityMeasure π → CountablePrior π → VanishingRisk P π g) ↔
      Separates (fun i => (P i).law) g := by
  refine ⟨fun h x y hn => ?_, fun h π hp hc =>
    (vanishingRisk_iff_atoms hc hg).mpr fun x y _ _ => h x y⟩
  have hv := h (pairPrior x y : Measure W) inferInstance (pairPrior_countable x y)
  exact hv.separates_atoms hg (pairPrior_atoms x y).1 (pairPrior_atoms x y).2 hn

end Rati.SLT.LawFamily
