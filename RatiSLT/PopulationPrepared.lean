/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationQuestions
import Rati.Learning.BinaryPrepared

/-!
# A bound on the entire adaptive tree

The list contains every question the survey can ask, including
those on branches that were never taken. Each stage can have a
different list, decision tree, and number of available questions.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Experiments BinaryLink

variable {W D : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace D] {F : ProbabilityMeasure W → D} {k : ℕ}
    {V I Y : ℕ → Type*} [∀ i, Fintype (V i)] [∀ i, Fintype (Y i)]
    {N : ℕ → ℕ} {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

omit [CompactSpace W] in
theorem observes_prepared (G : ∀ i, LawFamily W (V i))
    (hc : ∀ i v, Continuous fun μ => (G i).population μ v)
    (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (b : ∀ i, I i → Channel (V i) Bool ℝ)
    (H : ∀ i, (Fin (N i) → V i) → ProbDist (Fin (N i) → Y i) ℝ)
    (h : ∀ i, FromList (b i) (L i) (H i)) :
    ∃ u : ∀ i, I i → (mixtures W).Test, Mixtures.Observes
      (fun i μ => (((G i).population μ).iid (N i)).bind (H i)) u := by
  have ha (i : ℕ) (j : I i) :
      (mixtures W).Affine (fun μ => ((G i).population μ).bind (b i j).kernel true) := by
    simp_rw [population, ← average_postprocess]
    exact affine_mean (f := fun w => ((G i).postprocess (b i j)).law w true)
      (fun μ => integrable _ _ _)
  refine ⟨fun i j => ⟨_, ha i j⟩, fun i μ ν e => (h i).same fun j => prob_ext (e j), ?_⟩
  intro i z
  simp only [ProbDist.bind_apply, ProbDist.iid_apply]
  exact continuous_finsetSum _ fun _ _ =>
    (continuous_finsetProd _ fun _ _ => hc _ _).mul continuous_const

theorem fromMeans_prepared [Nonempty (ProbabilityMeasure W)] [∀ i, Fintype (I i)]
    (G : ∀ i, LawFamily W (V i)) (hc : ∀ i v, Continuous fun μ => (G i).population μ v)
    (hf : Continuous F) (h : Prepared L (fun i => (G i).population) I F)
    (hk : ∃ᶠ i in atTop, Fintype.card (I i) ≤ k) : FromMeans k F := by
  obtain ⟨b, H, _, hh, h⟩ := h
  obtain ⟨_, he⟩ := observes_prepared G hc L b H hh
  exact fromMeans_of_observes he h hf hk

omit [MetricSpace D] in
/-- At each fixed size that bounds the available list infinitely
often, the target must factor through that many averages. -/
def FitsQuestions (I : ℕ → Type*) [∀ i, Fintype (I i)] (F : ProbabilityMeasure W → D) : Prop :=
  ∀ k : ℕ, (∃ᶠ i in atTop, Fintype.card (I i) ≤ k) → FromMeans k F

theorem fits_prepared [Nonempty (ProbabilityMeasure W)] [∀ i, Fintype (I i)]
    (G : ∀ i, LawFamily W (V i)) (hc : ∀ i v, Continuous fun μ => (G i).population μ v)
    (hf : Continuous F) (h : Prepared L (fun i => (G i).population) I F) :
    FitsQuestions I F :=
  fun _ hk => fromMeans_prepared G hc hf h hk

end Rati.SLT.LawFamily
