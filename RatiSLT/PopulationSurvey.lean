/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.PopulationTests
import Rati.Learning.SurveyRandom

/-!
# Exact threshold for fixed lists of questions

A question answered with one of A possible labels contributes
at most A−1 independent population averages. To recover a feature
distribution with infinite range the product of this number and the
number of questions must diverge. Independent private coins are
allowed even in the impossibility result.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Panel
open Panel.RandomReport

variable {W X : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W] [CompactSpace W]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    {M : HistoryModel W} {n N : ℕ → ℕ} {f : W → X}
    {Q A : ℕ → Type*} [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)]

theorem answers_grow (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) (h : Survey.Mixed M.panel (featureLaw f) n N Q A) :
    Tendsto (fun i => Survey.dimension (Q i) (A i)) atTop atTop := by
  classical
  obtain ⟨G, q, d, hd⟩ := h
  let a (i : ℕ) := Classical.arbitrary (A i)
  let T (i : ℕ) := Q i × {b : A i // ¬ b = a i}
  let L (i : ℕ) (j : Q i) := (M.rows (n i)).postprocess (G i j)
  have u (i : ℕ) : Fintype.card (T i) = Survey.dimension (Q i) (A i) := by
    unfold T Survey.dimension
    rw [Fintype.card_prod, Fintype.card_subtype_compl (fun b => b = a i),
      Fintype.card_subtype_eq]
  simp_rw [← u]
  refine tests_grow (Q := T) (K := fun i μ =>
      independent (M.panel.law (n i) μ) (G i ∘ q i)) (R := d) hf hi
    (fun i => Survey.continuous_independent (hc.regular _) _) hd
    (fun i t w => (L i t.1).law w t.2.val)
    (fun i t => (L i t.1).measurable t.2.val) ?_
  intro i μ ν e
  unfold independent
  apply congrArg
  funext j
  change ((M.rows (n i)).average (μ : Measure W)).bind (G i (q i j)).kernel =
    ((M.rows (n i)).average (ν : Measure W)).bind (G i (q i j)).kernel
  rw [← LawFamily.average_postprocess, ← LawFamily.average_postprocess]
  exact Survey.agree_except (a i) _ _ fun b hb => e (q i j, ⟨b, hb⟩)

variable [∀ i, Nonempty (Q i)]

/-- The sharp criterion holds even if the questions and answer
alphabets change with sample size and the decoder is arbitrary. -/
theorem survey_iff (hc : M.ContinuousRows) (hf : Continuous f) (hi : (range f).Infinite) :
    Survey.Mixed M.panel (featureLaw f) n N Q A ↔
      Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
        Tendsto (fun i => Survey.dimension (Q i) (A i)) atTop atTop := by
  constructor
  · intro h
    obtain ⟨p, hn, hN⟩ := (feature_resources hc hf hi).mp (Survey.raw h)
    exact ⟨p, hn, hN, answers_grow hc hf hi h⟩
  rintro ⟨p, hn, hN, hu⟩
  obtain ⟨_, w, _⟩ := hi.nonempty
  let _ : Nonempty (ProbabilityMeasure W) := ⟨⟨Measure.dirac w, inferInstance⟩⟩
  exact Survey.mixed (Survey.possible (Survey.uniform (p.along hn) hc.regular
    (continuous_featureLaw hf) hN hu))

/-- One can replace the private coins by deterministic questions
while strengthening pointwise consistency to uniform consistency. -/
theorem deterministic_survey_iff (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) :
    Survey.Achievable M.panel (featureLaw f) n N Q A ↔
      Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
        Tendsto (fun i => Survey.dimension (Q i) (A i)) atTop atTop := by
  refine ⟨fun h => (survey_iff hc hf hi).mp (Survey.mixed (Survey.possible h)),
    fun ⟨p, hn, hN, hu⟩ => ?_⟩
  obtain ⟨_, w, _⟩ := hi.nonempty
  let _ : Nonempty (ProbabilityMeasure W) := ⟨⟨Measure.dirac w, inferInstance⟩⟩
  exact Survey.uniform (p.along hn) hc.regular (continuous_featureLaw hf) hN hu

end Rati.SLT.BinaryEvidence.HistoryModel
