/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationAffine
import Rati.Learning.FrameMinimal

/-!
# How many population means does a decision need?

The scores in a sufficient list can be chosen to measure exactly
what survives in the decision in every background. A sequence of
moving lists no longer than k at infinitely many stages forces
such a fixed list at the population level.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Experiments MeasureTheory.LevyProkhorov

variable {W D : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace D] {F : ProbabilityMeasure W → D} {d k : ℕ}
    {o : ProbabilityMeasure W} {a : Fin d → ProbabilityMeasure W}
    {v : ProbabilityMeasure W → Fin d → ℝ}

omit [MetricSpace D] in
/-- The target factors through k population averages of continuous
scores. Redundant scores are allowed, including constant ones. -/
def FromMeans (k : ℕ) (F : ProbabilityMeasure W → D) : Prop :=
  ∃ g : Fin k → W → ℝ, (∀ i, Continuous (g i)) ∧
    ∀ μ ν, (∀ i, populationMean (g i) μ = populationMean (g i) ν) → F μ = F ν

theorem frame_mean (h : (mixtures W).Frame F o a v) (i : Fin d) :
    (fun μ => v μ i) = populationMean (fun w => v (diracProba w) i) :=
  affine_eq_mean ((continuous_apply i).comp h.continuous) (h.test i)

theorem frame_means (h : (mixtures W).Frame F o a v) (hk : d ≤ k) :
    ∃ g : Fin k → W → ℝ, (∀ i, Continuous (g i)) ∧ ∀ μ ν,
      (∀ i, populationMean (g i) μ = populationMean (g i) ν) ↔ (mixtures W).Same F μ ν := by
  let f (i : Fin d) (w : W) := v (diracProba w) i
  let g (i : Fin k) := if hi : i.val < d then f ⟨i.val, hi⟩ else (fun _ : W => (0 : ℝ))
  have he (i : Fin d) (μ : ProbabilityMeasure W) :
      populationMean (f i) μ = v μ i := congrFun (frame_mean h i).symm μ
  refine ⟨g, fun i => ?_, fun μ ν => ?_⟩
  · unfold g
    split
    · exact ((continuous_apply _).comp h.continuous).comp continuous_diracProba
    exact continuous_const
  rw [← h.same]
  constructor
  · intro e
    funext j
    simpa [g, j.isLt, he] using e (Fin.castLE hk j)
  intro e i
  unfold g
  split
  · rw [he, he, e]
  simp [populationMean]

variable [Nonempty (ProbabilityMeasure W)]

theorem FromMeans.frame (h : FromMeans k F) (hf : Continuous F) (o : ProbabilityMeasure W) :
    ∃ d ≤ k, ∃ (a : Fin d → ProbabilityMeasure W) (v : ProbabilityMeasure W → Fin d → ℝ),
      (mixtures W).Frame F o a v := by
  obtain ⟨g, hg, he⟩ := h
  let u (i : Fin k) : (mixtures W).Test := ⟨populationMean (g i), affine_mean fun _ =>
    (hg i).integrable_of_hasCompactSupport (.of_compactSpace _)⟩
  have hd : Mixtures.Determines u F := he
  simpa only [Fintype.card_fin] using hd.frame hf o

/-- Remove every variation in the scores that the decision cannot
detect even with a freely chosen common background. -/
theorem FromMeans.exact (h : FromMeans k F) (hf : Continuous F) :
    ∃ g : Fin k → W → ℝ, (∀ i, Continuous (g i)) ∧ ∀ μ ν,
      (∀ i, populationMean (g i) μ = populationMean (g i) ν) ↔ (mixtures W).Same F μ ν := by
  obtain ⟨_, hd, _, _, he⟩ := h.frame hf (Classical.arbitrary _)
  exact frame_means he hd

theorem fromMeans_of_observes {A I : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (I i)]
    {P : Sequence (ProbabilityMeasure W) A} {R : Rule A D} {u : ∀ i, I i → (mixtures W).Test}
    (h : Mixtures.Observes P u) (hc : Consistent P F R) (hf : Continuous F)
    (hk : ∃ᶠ i in atTop, Fintype.card (I i) ≤ k) : FromMeans k F := by
  obtain ⟨_, hd, _, _, he⟩ := h.frame hc hf hk (Classical.arbitrary _)
  obtain ⟨g, hg, hm⟩ := frame_means he hd
  exact ⟨g, hg, fun μ ν e => ((hm μ ν).mp e).eq⟩

end Rati.SLT.LawFamily
