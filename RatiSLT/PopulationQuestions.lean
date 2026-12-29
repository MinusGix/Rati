/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationDimension
import Rati.Learning.BinaryMenu

/-!
# A limited number of local questions

Question distributions, assignments and output channels can all
change with the stage. The number of available questions only has
to be small on a subsequence for the lower bound to apply.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Experiments BinaryLink

variable {W D : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace D] {F : ProbabilityMeasure W → D} {k : ℕ}
    {A I Y : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (Y i)]
    {N : ℕ → ℕ} {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

omit [CompactSpace W] in
/-- The entire received law factors through one affine probability per question. -/
theorem observes_replies (G : ∀ i, LawFamily W (A i))
    (hc : ∀ i a, Continuous fun μ => (G i).population μ a)
    (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (b : ∀ i, I i → Channel (A i) Bool ℝ) (q : ∀ i, Fin (N i) → I i) :
    ∃ u : ∀ i, I i → (mixtures W).Test, Mixtures.Observes
      (fun i μ => receive (L i) (q i) (fun j => ((G i).population μ).bind (b i j).kernel)) u := by
  have ha (i : ℕ) (j : I i) :
      (mixtures W).Affine (fun μ => ((G i).population μ).bind (b i j).kernel true) := by
    simp_rw [population, ← average_postprocess]
    exact affine_mean (f := fun w => ((G i).postprocess (b i j)).law w true)
      (fun μ => integrable _ _ _)
  refine ⟨fun i j => ⟨_, ha i j⟩, fun i μ ν e => ?_, fun i a => ?_⟩
  · exact congrArg (receive (L i) (q i)) (funext fun j => prob_ext (e j))
  simp only [receive, ProbDist.pi_apply, ProbDist.bind_apply]
  exact continuous_finsetProd _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_finsetSum _ fun w _ => (hc _ w).mul continuous_const).mul continuous_const

variable [Nonempty (ProbabilityMeasure W)]

theorem fromMeans_subsequence [∀ i, Fintype (I i)] (G : ∀ i, LawFamily W (A i))
    (hc : ∀ i a, Continuous fun μ => (G i).population μ a)
    (hf : Continuous F) (b : ∀ i, I i → Channel (A i) Bool ℝ) (q : ∀ i, Fin (N i) → I i)
    {R : Rule (fun i => Fin (N i) → Y i) D}
    (h : Consistent (fun i μ =>
      receive (L i) (q i) (fun j => ((G i).population μ).bind (b i j).kernel)) F R)
    (hk : ∃ᶠ i in atTop, Fintype.card (I i) ≤ k) : FromMeans k F := by
  obtain ⟨_, he⟩ := observes_replies G hc L b q
  exact fromMeans_of_observes he h hf hk

theorem fromMeans_questions (G : ∀ i, LawFamily W (A i))
    (hc : ∀ i a, Continuous fun μ => (G i).population μ a)
    (hf : Continuous F) (h : Questions L (fun i => (G i).population) (Fin k) F) :
    FromMeans k F := by
  obtain ⟨b, q, R, he⟩ := h
  exact fromMeans_subsequence (L := L) (I := fun _ => Fin k) G hc hf b q he
    (Eventually.frequently (.of_forall fun i => (Fintype.card_fin k).le))

/-- Only the means invariant under permissible substitutions need be
estimated. A given sufficient list can also contain inaccessible scores. -/
theorem FromMeans.questions [NeZero k] {P : Sequence (ProbabilityMeasure W) A}
    (h : FromMeans k F) (hf : Continuous F)
    (hs : Tendsto (fun i => BinaryLink.total (L i)) atTop atTop)
    (he : ∀ g : W → ℝ, Continuous g →
      (∀ μ ν, (mixtures W).Same F μ ν → populationMean g μ = populationMean g ν) →
        SmallScores L P (populationMean g)) : QuestionsUniform L P (Fin k) F := by
  obtain ⟨g, hg, hd⟩ := h.exact hf
  have hu (i) := he (g i) (hg i) fun μ ν e => (hd μ ν).mpr e i
  exact (SmallScores.questions hu hs).transfer (fun i => continuous_populationMean (hg i)) hf
    fun μ ν e => ((hd μ ν).mp e).eq

end Rati.SLT.LawFamily
