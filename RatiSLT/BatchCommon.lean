/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchLocalLimit
import RatiSLT.PopulationAffine

/-!
# One common randomized question on a fresh panel

Every learnable continuous population mean can be recovered using
one question per stage, even when all available moment orders are
needed. Conversely, a nonconstant continuous target requires a
unique normalized score on individuals.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {D : Type*} [MetricSpace D]
    {F : Population → D} {μ ν : Population} {g : Signal → ℝ}

theorem affine_moment (k : ℕ) : (mixtures Signal).Affine (moment k) :=
  affine_mean (power_integrable k)

theorem fromMoments_score {P : ℕ → Prop} (hg : Reads F μ ν g) (h : FromMoments P F) :
    FromMoments P (populationMean g) := by
  intro ρ σ he
  apply hg.2.eq_iff.mpr
  intro τ t ht
  apply h
  intro j hj hp
  rw [affine_moment j _ _ _ ht, affine_moment j _ _ _ ht, he j hj hp]

/-- Mix the scores for finitely many moments into one question.
The number of moments used can grow with the desired precision. -/
theorem score_from_moments (hs : Vanishing S) (hg : Continuous g)
    (h : FromMoments (LinkAvailable S L) (populationMean g))
    (ht : Tendsto (fun i => BinaryLink.total (L i)) atTop atTop) :
    SmallScores L S.individual (populationMean g) := by
  let I := {j : ℕ // 0 < j ∧ LinkAvailable S L j}
  refine SmallScores.of_tests (u := fun j : I => moment j.val)
    (continuous_populationMean hg)
    (affine_mean fun _ => hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun j => continuous_moment _) (fun j => affine_moment j.val) ?_ ?_ ht
  · exact fun ρ σ he => h ρ σ fun j hj hp => he ⟨j, hj, hp⟩
  exact fun j => SmallScores.of_bias (j.property.2.calibrated hs j.property.1)

theorem one_of_constant (h : ∀ μ ν, F μ = F ν) : OneUniform L S.individual F := by
  refine ⟨fun _ => Channel.ofDet fun _ => false, fun _ _ => F neutral,
    fun ε hε δ hδ => .of_forall fun i μ => ?_⟩
  simp [error, h neutral μ, ProbDist.chance, hε.not_ge, ProbDist.expect_const, hδ.le]

/-- For continuous population means, allowing adaptive surveys gives
exactly the same decision power as one common randomized question. -/
theorem one_mean_iff_adaptive (hs : Vanishing S) (hg : Continuous g) :
    OneUniform L S.individual (populationMean g) ↔ Adaptive L S.individual (populationMean g) := by
  refine ⟨fun h => h.pointwise.adaptive, fun h => ?_⟩
  by_cases he : ∀ μ ν, populationMean g μ = populationMean g ν
  · exact one_of_constant he
  push Not at he
  obtain ⟨μ, ν, hn⟩ := he
  have hf := continuous_populationMean hg
  have ht := h.central.grows (infinite_population_target hf hn)
  exact (score_from_moments hs hg ((adaptive_iff hs hf).mp h) ht).one ht

theorem reads_of_one (hf : Continuous F) (hne : F μ ≠ F ν)
    (h : OneQuestion L S.individual F) : ∃! g, Reads F μ ν g := by
  obtain ⟨Q, R, h⟩ := h
  exact reads_of_scalar (scalar_replies (fun i => records (S.m i) (S.d i))
    (fun _ => continuous_record _ _) L Q) h hf hne

theorem one_of_reads (hs : Vanishing S) (hg : Reads F μ ν g)
    (h : FromMoments (LinkAvailable S L) F) : OneUniform L S.individual F := by
  have : Nonempty Population := ⟨neutral⟩
  have ha := (adaptive_iff hs (continuous_populationMean hg.1)).mpr (fromMoments_score hg h)
  exact ((one_mean_iff_adaptive hs hg.1).mpr ha).transfer
    (continuous_populationMean hg.1) hg.2.target hg.2.determines

/-- The common-question restriction adds exactly one condition to
the criterion for arbitrary adaptive surveys. -/
theorem one_question_iff (hs : Vanishing S) (hf : Continuous F) (hne : F μ ≠ F ν) :
    OneQuestion L S.individual F ↔
      FromMoments (LinkAvailable S L) F ∧ ∃ g, Reads F μ ν g := by
  refine ⟨fun h => ⟨(adaptive_iff hs hf).mp h.adaptive, (reads_of_one hf hne h).exists⟩, ?_⟩
  rintro ⟨h, _, hg⟩
  exact (one_of_reads hs hg h).pointwise

theorem one_uniform_iff (hs : Vanishing S) (hf : Continuous F) :
    OneUniform L S.individual F ↔ OneQuestion L S.individual F := by
  refine ⟨OneUniform.pointwise, fun h => ?_⟩
  by_cases he : ∀ μ ν, F μ = F ν
  · exact one_of_constant he
  push Not at he
  obtain ⟨μ, ν, hn⟩ := he
  obtain ⟨ha, _, hg⟩ := (one_question_iff hs hf hn).mp h
  exact one_of_reads hs hg ha

end Rati.SLT.DiscountProbe.FreshPanel
