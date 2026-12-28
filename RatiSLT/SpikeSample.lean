/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeExperiment

/-! # Changing the realization and units of a likelihood experiment -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}
open scoped Topology

variable {Y : Type*} [MeasurableSpace Y] {Z : Y → Ω} {Q : Measure Y}

theorem Experiment.comp (h : Experiment P S K t c C p M F D)
    (hz : MeasurePreserving Z Q P) :
    Experiment Q S K t c C p M (fun y => F (Z y)) (D ∘ Z) := by
  have he (f : Ω → ℝ) (hi : Integrable f P) :
      (∫ y, f (Z y) ∂Q) = ∫ ω, f ω ∂P := by
    rw [← hz.map_eq] at hi ⊢
    rw [integral_map hz.measurable.aemeasurable hi.aestronglyMeasurable]
  have hm : Measurable fun z : Y × W => (Z z.1, z.2) :=
    (hz.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨h.joint.comp hm, fun y => h.nonneg (Z y), ?_, ?_, ?_,
    hz.quasiMeasurePreserving.ae h.upper⟩
  · intro w hw
    obtain ⟨hi, hu⟩ := h.mean w hw
    exact ⟨hz.integrable_comp_of_integrable hi, (he _ hi).trans hu⟩
  · intro w hw
    obtain ⟨hi, hu⟩ := h.second w hw
    exact ⟨hz.integrable_comp_of_integrable hi, (he _ hi).trans_le hu⟩
  · exact ⟨hz.integrable_comp_of_integrable h.moment.1, (he _ h.moment.1).trans_le h.moment.2⟩

theorem Experiment.change_loss (h : Experiment P S K t c C p M F D)
    {K' : W → ℝ} {c' C' : ℝ} (he : ∀ w ∈ S, c * K w = c' * K' w)
    (he' : ∀ w ∈ S, C * K w = C' * K' w) :
    Experiment P S K' t c' C' p M F D := by
  refine ⟨h.joint, h.nonneg, h.mean, ?_, h.moment, ?_⟩
  · intro w hw
    rw [mul_left_comm C', ← he' w hw, mul_left_comm]
    exact h.second w hw
  · filter_upwards [h.upper] with ω hω
    intro w hw
    rw [← he w hw]
    exact hω w hw

end Rati.SLT.Spike
