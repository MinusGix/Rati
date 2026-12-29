/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorPerturbation

/-! # Redistributing mixture mass with a fixed feature law

If all components induce exactly the same law of an observable,
the original mixture and every reweighting agree on that law.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory ProbabilityTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {x : W}
    (ρ : ℕ → ProbabilityMeasure W)
    (f : ℕ → ℕ) (t : unitInterval)
variable {U : Type*} [MeasurableSpace U] {g : W → U} {ω : Measure U}

theorem geometric_map (hg : Measurable g)
    (h : ∀ j, (ρ j : Measure W).map g = ω) :
    (geometricMixture ρ : Measure W).map g = ω := by
  ext s hs
  rw [Measure.map_apply hg hs, ← h 0, Measure.map_apply hg hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine geometric_event ρ (hg hs) (fun j => ?_)
  have hh := congrArg (fun μ : Measure U => μ s) ((h j).trans (h 0).symm)
  simp only [Measure.map_apply hg hs] at hh
  rw [Measure.real, hh]

theorem reweighted_map (hg : Measurable g)
    (h : ∀ j, (ρ j : Measure W).map g = ω) :
    (reweighted ρ f t : Measure W).map g = ω := by
  ext s hs
  rw [Measure.map_apply hg hs, ← h 0, Measure.map_apply hg hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine reweighted_event ρ f t (hg hs) (fun j => ?_)
  have hh := congrArg (fun μ : Measure U => μ s) ((h j).trans (h 0).symm)
  simp only [Measure.map_apply hg hs] at hh
  rw [Measure.real, hh]

end Rati.SLT.LawFamily
