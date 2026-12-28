/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RandomizedLimit
import RatiSLTExamples.JointDecision

/-!
# Randomized full records and deterministic integer messages

Allow any probability law of the report conditional on the record.
The same criterion characterizes randomized consistency and strong
deterministic recovery from the two integer messages.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning BinaryEvidence MeasureTheory

variable {Θ Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
  {p : Θ → ℝ × ℝ} {g : Θ → Y}

def randomPointwise (p : Θ → ℝ × ℝ) (g : Θ → Y) : Prop :=
  ∃ M : ∀ n, Row n → Measure Y, (∀ n a, IsProbabilityMeasure (M n a)) ∧
    ∀ θ, RandomConcentration (fun n => experiment n (p θ)) M (g θ)

theorem randomPointwise.pointwise (h : randomPointwise p g) : pointwise p g := by
  obtain ⟨M, hM, h⟩ := h
  exact ⟨fun n a => RandomConcentration.center (M n a) n, fun θ => (h θ).deterministic⟩

variable [OpensMeasurableSpace Y]

theorem random_iff : randomPointwise p g ↔ pointwise p g := by
  refine ⟨randomPointwise.pointwise, fun h => ?_⟩
  obtain ⟨E, hE⟩ := h
  exact ⟨fun n a => Measure.dirac (E n a), fun _ _ => inferInstance,
    fun θ => RandomConcentration.dirac (hE θ)⟩

theorem random_iff_strongCode (hp : ∀ θ, admissiblePair (p θ)) :
    randomPointwise p g ↔ strongCode p g :=
  random_iff.trans (strongCode_iff hp).symm

theorem random_iff_factors (hp : ∀ θ, admissiblePair (p θ)) :
    randomPointwise p g ↔ factors p g :=
  random_iff.trans (pointwise_iff hp)

end Rati.SLT.DiscountProbe.Ages.SpeedBand
