/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationAffine
import Rati.Learning.ScalarEstimation
import Rati.Learning.TwoPointLoss

/-!
# One common question can be as costly as no observations

On a connected type space a population and some point mass give
precisely the same yes probability. For decisions zero at every
point mass and attaining one, the constant one-half estimator
is minimax at every panel size.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Experiments BinaryLink

variable {W A Y : Type*} [MetricSpace W] [CompactSpace W] [PreconnectedSpace W]
    [MeasurableSpace W] [BorelSpace W] [Fintype A] [Fintype Y] {n : ℕ}

theorem reply_point (G : LawFamily W A)
    (hc : ∀ a, Continuous fun μ => G.population μ a)
    (b : Channel A Bool ℝ) (μ : ProbabilityMeasure W) :
    ∃ x : W, (G.population (diracProba x)).bind b.kernel =
      (G.population μ).bind b.kernel := by
  let v (ν : ProbabilityMeasure W) := (G.population ν).bind b.kernel true
  have hv : Continuous v := by
    simp only [v, ProbDist.bind_apply]
    exact continuous_finsetSum _ fun a _ => (hc a).mul continuous_const
  have ha : (mixtures W).Affine v := by
    simp_rw [v, population, ← average_postprocess]
    exact affine_mean (f := fun x => (G.postprocess b).law x true)
      (fun ν => integrable _ _ _)
  let g := v ∘ diracProba
  have hg : Continuous g := hv.comp continuous_diracProba
  have h : populationMean g μ ∈ range g :=
    (isPreconnected_range hg).convex.integral_mem (isCompact_range hg).isClosed
      (.of_forall fun x => mem_range_self x)
      (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
  obtain ⟨x, hx⟩ := h
  exact ⟨x, prob_ext (hx.trans (congrFun (affine_eq_mean hv ha).symm μ))⟩

theorem common_risk (G : LawFamily W A)
    (hc : ∀ a, Continuous fun μ => G.population μ a)
    (L : Fin n → Channel Bool Y ℝ) (b : Channel A Bool ℝ)
    {F : ProbabilityMeasure W → ℝ} (hb : ∀ μ, F μ ∈ Icc (0 : ℝ) 1)
    (hz : ∀ x, F (diracProba x) = 0) {μ : ProbabilityMeasure W} (ho : F μ = 1) :
    minimaxMSE (fun ν => replies L ((G.population ν).bind b.kernel)) F = 1/4 := by
  let P (ν) := replies L ((G.population ν).bind b.kernel)
  have : Nonempty (ProbabilityMeasure W) := ⟨μ⟩
  apply le_antisymm
  · apply minimaxMSE_le (fun _ => 1/2)
    intro ν
    rw [ProbDist.expect_const]
    nlinarith [(hb ν).1, (hb ν).2]
  obtain ⟨x, hx⟩ := reply_point G hc b μ
  have he : P (diracProba x) = P μ := congrArg (replies L) hx
  apply le_minimaxMSE (M := 1) (fun ν => by rw [abs_of_nonneg (hb ν).1]; exact (hb ν).2)
  intro f c h
  have hy := (two_point_square_loss (P (diracProba x)) (P μ)
    (F (diracProba x)) (F μ) f).trans (max_le (h _) (h _))
  norm_num [he, tvDist_self, hz, ho] at hy
  exact hy

end Rati.SLT.LawFamily
