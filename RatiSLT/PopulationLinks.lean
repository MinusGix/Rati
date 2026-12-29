/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.PopulationSurvey
import RatiSLT.OneBitPopulation
import Rati.Learning.SurveyLinkUniform

/-!
# Noisy reports and the population consistency threshold

The known reporting channel may be different for every person and at
every stage. Even central access with feedback requires an unbounded
sum of strengths. A growing question list and deterministic local bits
suffice to match it.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Panel BinaryLink

variable {W X : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W] [CompactSpace W]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    {M : HistoryModel W} {n N : ℕ → ℕ} {f : W → X}
    {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

theorem feature_central_iff (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) :
    Central K (M.panel.experiments n N) (featureLaw f) ↔
      Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧
        Tendsto (fun i => total (K i)) atTop atTop := by
  have a := infinite_feature_laws hi
  obtain ⟨_, μ, _⟩ := a.nonempty
  let _ : Nonempty (ProbabilityMeasure W) := ⟨μ⟩
  constructor
  · intro h
    obtain ⟨p, hn, _⟩ := (feature_resources hc hf hi).mp h.raw
    exact ⟨p, hn, h.grows a⟩
  rintro ⟨p, hn, hs⟩
  exact (Survey.central_iff hc.regular (continuous_featureLaw hf) a).mpr ⟨p.along hn, hs⟩

variable {Q : ℕ → Type*} [∀ i, Fintype (Q i)] [∀ i, Nonempty (Q i)]

/-- The question budget concerns distinct ways to choose the input
bit, before it passes through that person's link. -/
theorem feature_sent_iff (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) :
    Survey.Sent M.panel (featureLaw f) n Q K ↔
      Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧
        Tendsto (fun i => total (K i)) atTop atTop ∧
        Tendsto (fun i => Fintype.card (Q i)) atTop atTop := by
  constructor
  · intro h
    obtain ⟨p, hn, hs⟩ := (feature_central_iff hc hf hi).mp h.central
    refine ⟨p, hn, hs, ?_⟩
    simpa [Survey.dimension] using answers_grow hc hf hi h.mixed
  rintro ⟨p, hn, hs, hq⟩
  obtain ⟨_, w, _⟩ := hi.nonempty
  let _ : Nonempty (ProbabilityMeasure W) := ⟨⟨Measure.dirac w, inferInstance⟩⟩
  exact (Survey.link_uniform (p.along hn) hc.regular (continuous_featureLaw hf) hq hs).sent

theorem feature_local_iff (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) :
    Survey.Local M.panel (featureLaw f) n Q K ↔
      Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧
        Tendsto (fun i => total (K i)) atTop atTop ∧
        Tendsto (fun i => Fintype.card (Q i)) atTop atTop := by
  refine ⟨fun h => (feature_sent_iff hc hf hi).mp h.sent, ?_⟩
  rintro ⟨p, hn, hs, hq⟩
  obtain ⟨_, w, _⟩ := hi.nonempty
  let _ : Nonempty (ProbabilityMeasure W) := ⟨⟨Measure.dirac w, inferInstance⟩⟩
  exact Survey.link_uniform (p.along hn) hc.regular (continuous_featureLaw hf) hq hs

end Rati.SLT.BinaryEvidence.HistoryModel
