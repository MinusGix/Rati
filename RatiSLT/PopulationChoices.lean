/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationPrepared
import Rati.Learning.BinaryActionEvidence

/-!
# The number of measurements needed for a menu of actions

Although a survey may choose questions based on earlier answers,
the affine dimension of its observable payoff differences cannot
exceed the size of the list. This is a restriction on the list
prepared at a stage, including unused branches.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Experiments BinaryLink

variable {W D I B : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace D] {F : ProbabilityMeasure W → D} [Fintype B] [Nonempty B]
    {u : I → ProbabilityMeasure W → B → ℝ}
    {V J Y : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (Y i)]
    {N : ℕ → ℕ} {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

omit [CompactSpace W] in
theorem affine_population (G : ∀ i, LawFamily W (V i)) (i : ℕ) (a : V i) :
    (mixtures W).Affine (fun μ => (G i).population μ a) :=
  affine_mean (f := fun w => (G i).law w a) (fun _ => (G i).integrable _ _)

theorem fits_actions [Nonempty (ProbabilityMeasure W)] [∀ i, Fintype (J i)]
    (G : ∀ i, LawFamily W (V i)) (hc : ∀ i v, Continuous fun μ => (G i).population μ v)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures W).Affine (fun μ => u i μ a))
    (h : PreparedActions L (fun i => (G i).population) J u)
    (hf : Continuous F) (hg : FromGaps u F) :
    FitsQuestions J F := by
  classical
  obtain ⟨b, H, hh, hr⟩ := h
  obtain ⟨f, ho⟩ := observes_prepared G hc L b H hh
  obtain ⟨s, Q, he, R, hR⟩ := ho.action_read hu ha hr hf hg
  exact fun _ hk => fromMeans_of_observes he hR hf hk

omit [BorelSpace W] [CompactSpace W] [MetricSpace D] in
theorem FromMeans.congr {Z : Type*} {G : ProbabilityMeasure W → Z} {k : ℕ}
    (he : ∀ x y, F x = F y ↔ G x = G y) : FromMeans k F ↔ FromMeans k G := by
  unfold FromMeans
  simp only [he]

omit [BorelSpace W] [CompactSpace W] [MetricSpace D] in
theorem FitsQuestions.congr [∀ i, Fintype (J i)] {Z : Type*} {G : ProbabilityMeasure W → Z}
    (he : ∀ x y, F x = F y ↔ G x = G y) : FitsQuestions J F ↔ FitsQuestions J G := by
  unfold FitsQuestions
  simp only [FromMeans.congr he]

end Rati.SLT.LawFamily
