/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.WeakPanel
import Rati.Learning.PanelCommunication

/-!
# Weak recovery of a feature distribution using one bit per participant

Even an arbitrary central encoder that reads every person's full
history must send a growing number of bits. When the bit budget
is at most the panel size, the same condition suffices for a
noninteractive schedule of yes-or-no prefix questions.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter Panel.OneBit
open scoped ENNReal Topology

variable {W X : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    {M : HistoryModel W} {n N B : ℕ → ℕ} {f : W → X}

theorem infinite_feature_laws (hi : (range f).Infinite) : (range (featureLaw f)).Infinite := by
  let δ (x : X) := LevyProkhorov.probabilityMeasureHomeomorph
    (⟨Measure.dirac x, inferInstance⟩ : ProbabilityMeasure X)
  have a : InjOn δ (range f) := by
    intro x _ y _ e
    have h : Measure.dirac x = Measure.dirac y :=
      congrArg ProbabilityMeasure.toMeasure
        (LevyProkhorov.probabilityMeasureHomeomorph.injective e)
    by_contra ne
    have w := congrArg (fun μ : Measure X => μ {x}) h
    simp [Ne.symm ne] at w
  refine (hi.image a).mono ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  refine ⟨⟨Measure.dirac w, inferInstance⟩, ?_⟩
  unfold featureLaw δ
  apply congrArg
  apply ProbabilityMeasure.toMeasure_injective
  change (Measure.dirac w).map f = Measure.dirac (f w)
  rw [Measure.map_dirac]

variable [CompactSpace W]

theorem feature_bits_iff (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) (u : ∀ i, B i ≤ N i) :
    Possible M.panel (featureLaw f) n N B ↔
      Panel.Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧ Tendsto B atTop atTop := by
  have a := infinite_feature_laws hi
  obtain ⟨_, μ, _⟩ := a.nonempty
  let _ : Nonempty (ProbabilityMeasure W) := ⟨μ⟩
  rw [communication_iff u hc.regular (continuous_featureLaw hf) a, feature_resources hc hf hi]
  exact ⟨fun ⟨⟨p, q, _⟩, s⟩ => ⟨p, q, s⟩,
    fun ⟨p, q, s⟩ => ⟨⟨p, q, tendsto_atTop_mono u s⟩, s⟩⟩

/-- Fix any selection of B distinct people, independently of the data.
Each answers one preassigned question. No answers are needed from anyone else. -/
theorem feature_schedule_iff (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) (g : ∀ i, Fin (B i) ↪ Fin (N i)) :
    Scheduled M.panel (featureLaw f) n g ↔
      Panel.Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧ Tendsto B atTop atTop := by
  have a := infinite_feature_laws hi
  obtain ⟨_, μ, _⟩ := a.nonempty
  let _ : Nonempty (ProbabilityMeasure W) := ⟨μ⟩
  rw [scheduled_iff g hc.regular (continuous_featureLaw hf) a]
  exact feature_bits_iff hc hf hi fun i => by
    simpa using Fintype.card_le_of_injective (g i) (g i).injective

end Rati.SLT.BinaryEvidence.HistoryModel
