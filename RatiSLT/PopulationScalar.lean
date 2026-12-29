/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationRange
import Rati.Learning.ScalarMixture
import Rati.Learning.BinarySignal

/-!
# One population probability feeding an arbitrary array of links

All people answer a single, possibly randomized question. Every
output probability is continuous in the population and determined
by the same affine statistic, the pre-transmission chance of yes.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Experiments BinaryLink

variable {W : Type*} [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]

def mixtures (W : Type*) [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W] :
    Mixtures (ProbabilityMeasure W) where
  mix := segment
  left μ ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [segment, projIcc, populationMix]
  right μ ν := by
    apply ProbabilityMeasure.toMeasure_injective
    simp [segment, projIcc, populationMix]
  continuous := continuous_segment

theorem affine_mean {f : W → ℝ} (hi : ∀ μ : ProbabilityMeasure W, Integrable f (μ : Measure W)) :
    (mixtures W).Affine (populationMean f) := by
  intro μ ν t ht
  change populationMean f (segment μ ν t) = _
  simpa only [projIcc_of_mem _ ht] using segment_mean t (hi μ) (hi ν)

variable {A Y : ℕ → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (Y i)] {N : ℕ → ℕ}

theorem scalar_replies (G : ∀ i, LawFamily W (A i))
    (hc : ∀ i a, Continuous fun μ => (G i).population μ a)
    (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ)
    (Q : ∀ i, Channel (A i) Bool ℝ) : ScalarObservation (mixtures W)
      (fun i μ => replies (L i) (((G i).population μ).bind (Q i).kernel))
      (fun i μ => ((G i).population μ).bind (Q i).kernel true) := by
  refine ⟨fun i => ?_, .of_forall fun i μ ν h => congrArg (replies (L i)) (prob_ext h), ?_⟩
  · simp_rw [population, ← average_postprocess]
    exact affine_mean (f := fun w => ((G i).postprocess (Q i)).law w true)
      (fun μ => integrable _ _ _)
  intro i a
  simp only [replies, ProbDist.pi_apply, ProbDist.bind_apply]
  exact continuous_finsetProd _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    (continuous_finsetSum _ fun w _ => (hc _ w).mul continuous_const).mul continuous_const

end Rati.SLT.LawFamily
