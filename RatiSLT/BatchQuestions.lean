/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchCommon
import RatiSLT.PopulationQuestions

/-!
# Exact question budgets for fresh panels

The moment condition controls accessibility. The minimum number
of population means controls how many distinct questions are
needed to attain it. The lower bound permits pointwise consistency
and changing questions. The construction works uniformly.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {D : Type*} [MetricSpace D]
    {F : Population → D} {k : ℕ}

theorem means_of_questions (hf : Continuous F) (h : Questions L S.individual (Fin k) F) :
    FromMeans k F := by
  have : Nonempty Population := ⟨neutral⟩
  exact fromMeans_questions (fun i => records (S.m i) (S.d i))
    (fun _ => continuous_record _ _) hf h

theorem questions_of_means [NeZero k] (hs : Vanishing S) (hf : Continuous F)
    (hm : FromMoments (LinkAvailable S L) F) (h : FromMeans k F) :
    QuestionsUniform L S.individual (Fin k) F := by
  have : Nonempty Population := ⟨neutral⟩
  by_cases he : ∀ μ ν, F μ = F ν
  · exact (one_of_constant he).questions
  push Not at he
  obtain ⟨μ, ν, hn⟩ := he
  have ha := (adaptive_iff hs hf).mpr hm
  have ht := ha.central.grows (infinite_population_target hf hn)
  apply h.questions hf ht
  intro g hg hu
  apply score_from_moments hs hg _ ht
  intro ρ σ e
  apply hu
  intro τ t h₁
  apply hm
  intro j hj hp
  rw [affine_moment j _ _ _ h₁, affine_moment j _ _ _ h₁, e j hj hp]

/-- Exact criterion with a fixed positive bound on the menu size. -/
theorem questions_iff [NeZero k] (hs : Vanishing S) (hf : Continuous F) :
    Questions L S.individual (Fin k) F ↔
      FromMoments (LinkAvailable S L) F ∧ FromMeans k F :=
  ⟨fun h => ⟨(adaptive_iff hs hf).mp h.adaptive, means_of_questions hf h⟩,
    fun h => (questions_of_means hs hf h.1 h.2).pointwise⟩

theorem questions_uniform_iff [NeZero k] (hs : Vanishing S) (hf : Continuous F) :
    QuestionsUniform L S.individual (Fin k) F ↔ Questions L S.individual (Fin k) F := by
  refine ⟨QuestionsUniform.pointwise, fun h => ?_⟩
  obtain ⟨hm, hg⟩ := (questions_iff hs hf).mp h
  exact questions_of_means hs hf hm hg

end Rati.SLT.DiscountProbe.FreshPanel
