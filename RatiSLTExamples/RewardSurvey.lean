/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.PopulationSurvey
import RatiSLTExamples.RewardPanel

/-!
# The exact questionnaire requirements for a population of rewards

Fix a question list and choose each person's question before seeing the
data. The same boundary holds for independent private randomization with
pointwise success and deterministic answers with uniform success.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan
open ProbeResponse BinaryEvidence.HistoryModel ProbabilityTheory Panel.OneBit
open scoped Topology

open Panel

variable {K : Set (ℝ × ℝ)} [CompactSpace K] {α : ℝ} {n N : ℕ → ℕ}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] {f : K → X}
    {Q A : ℕ → Type*} [∀ i, Fintype (Q i)] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (Q i)] [∀ i, Nonempty (A i)]

theorem reward_survey_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) :
    Survey.Achievable (restricted α K).panel (featureLaw f) n N Q A ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
        Tendsto (fun i => Survey.dimension (Q i) (A i)) atTop atTop := by
  rw [deterministic_survey_iff (continuous_records α hy) hf hi, panel_feature_iff ha hy hf]

theorem reward_random_survey_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) :
    Survey.Mixed (restricted α K).panel (featureLaw f) n N Q A ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop ∧
        Tendsto (fun i => Survey.dimension (Q i) (A i)) atTop atTop := by
  rw [survey_iff (continuous_records α hy) hf hi, panel_feature_iff ha hy hf]

/-- Even a different binary question at each sample size cannot
recover a whole infinite-range distribution if everyone answers
that same question. -/
theorem one_question_impossible (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) :
    ¬ Survey.Mixed (restricted α K).panel (featureLaw f) n N (fun _ => Unit) (fun _ => Bool) := by
  intro h
  have u := (reward_random_survey_iff ha hy hf hi).mp h
  obtain ⟨i, hi'⟩ := (u.2.2.2.eventually (eventually_ge_atTop 2)).exists
  norm_num [Survey.dimension] at hi'

end Rati.SLT.DiscountProbe.Saturating
