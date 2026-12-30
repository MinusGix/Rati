/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GeometricLimits
import RatiSLT.PriorSegment

/-! # Small changes to weights on the same countable list of priors

Any fraction strictly below one can be redistributed without
changing the null sets of a geometric mixture. This fraction
bounds the change of every prior event and the total variation
of the prior predictive distribution for any finite experiment.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory ProbabilityTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {x : W}
    (ρ : ℕ → ProbabilityMeasure W)
    (f : ℕ → ℕ) (t : unitInterval)

def reweighted : ProbabilityMeasure W :=
  priorMix (geometricMixture ρ) (geometricMixture (ρ ∘ f)) t

theorem reweighted_ac (ht : t.val < 1) :
    ((reweighted ρ f t : Measure W) ≪ (geometricMixture ρ : Measure W)) ∧
    ((geometricMixture ρ : Measure W) ≪ (reweighted ρ f t : Measure W)) := by
  refine ⟨Measure.AbsolutelyContinuous.add_left (Measure.smul_absolutelyContinuous)
    ((geometric_ac (ρ ∘ f) (fun j => component_ac ρ (f j))).smul_left _), ?_⟩
  exact (Measure.absolutelyContinuous_smul
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr ht)).ne').add_right _

theorem reweighted_value (s : Set W) :
    (reweighted ρ f t : Measure W).real s =
      (1 - t.val) * (geometricMixture ρ : Measure W).real s +
        t.val * (geometricMixture (ρ ∘ f) : Measure W).real s :=
  priorMix_value _ _ _ _

theorem reweighted_event {s : Set W} (hs : MeasurableSet s) {p : ℝ}
    (hp : ∀ j, (ρ j : Measure W).real s = p) :
    (reweighted ρ f t : Measure W).real s = p := by
  rw [reweighted_value, geometric_event ρ hs hp, geometric_event (ρ ∘ f) hs (fun j => hp (f j))]
  ring

theorem reweighted_close (s : Set W) :
    |(reweighted ρ f t : Measure W).real s - (geometricMixture ρ : Measure W).real s| ≤ t.val :=
  priorMix_close _ _ _ _

theorem reweighted_integral {g : W → ℝ}
    (h : ∀ σ : ProbabilityMeasure W, Integrable g (σ : Measure W)) :
    (∫ w, g w ∂(reweighted ρ f t : Measure W)) =
      (1 - t.val) * (∫ w, g w ∂(geometricMixture ρ : Measure W)) +
        t.val * (∫ w, g w ∂(geometricMixture (ρ ∘ f) : Measure W)) :=
  priorMix_integral _ _ _ h

theorem reweighted_predictive {A : Type*} [Fintype A] (P : LawFamily W A) :
    tvDist (P.average (reweighted ρ f t : Measure W))
      (P.average (geometricMixture ρ : Measure W)) ≤ t.val :=
  priorMix_predictive _ _ _ _

end Rati.SLT.LawFamily
