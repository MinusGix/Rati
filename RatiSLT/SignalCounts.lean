/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardEdge
import RatiSLT.SlowFisher
import Rati.Learning.RankThresholds

/-! # Coverage and deployment by ordinary count

The logarithmic Fisher law and the ordinary count law hold
simultaneously on every growing history of the same full-measure
event. The latter uses the extra condition of bounded information
gain on each fixed multiple of the sample size.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
open Fisher Tube

def referenceRank (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  NormalRank.rank (-H.fisherScore u X ω i)

theorem NormalSignal.truth_response (h : H.NormalSignal u X ω) (hu : |u| < 1)
    (hf : LocalPrior f u) :
    NormalRank.Response (H.fisherStep u X ω) (H.referenceRank u X ω)
      (H.credibility X ω f (Iic u)) id := by
  refine ⟨h.weights, NormalRank.of_reverse h.weights h.moments (by simp [referenceRank]),
    fun _ => Ioo_subset_Icc_self (NormalRank.mem _), continuousOn_id, ?_⟩
  have he := ((h.regular hu).truth hf).abs
  rw [abs_zero] at he
  simp only [Real.dist_eq]
  exact he

namespace StableSignal
variable (h : H.StableSignal u X ω) (hu : |u| < 1)
include h

theorem reference_stable :
    Stable (fun i => H.timePath X i ω) (H.referenceRank u X ω) :=
  NormalRank.reverse_stable h.slow (by simp [referenceRank])

variable (hg : BoundedGain (fun i => H.timePath X i ω))
include hu hg

theorem rank_laws (hf : LocalPrior f u) (ν : ProbabilityMeasure ℝ) :
    MapClusterPt ν atTop (countLaw (H.credibility X ω f (Iic u))) ↔
      ∃ p ∈ Icc (0 : ℝ) 1, pointLaw p = ν :=
  (h.truth_response hu hf).count_law h.reference_stable h.clock hg ν

theorem coverage_counts (hf : LocalPrior f u)
    (hl : 0 < l) (hr : r ≤ 1) (hle : l < r) :
    AllFrequencies count (fun i => H.credibility X ω f (Iic u) i ∈ Icc l r) := by
  obtain ⟨m, hm, hm'⟩ := exists_between hle
  have hk := h.truth_rank hu hf
  exact (h.truth_stable hu hf).all (P := fun y => y ∈ Icc l r) h.clock hg
    (hk.cluster h.weights ⟨(hl.trans hm).le, hm'.le.trans hr⟩)
    (hk.cluster h.weights (left_mem_Icc.mpr zero_le_one)) (Icc_mem_nhds hm hm')
    ((gt_mem_nhds hl).mono fun _ hx hy => hx.not_ge hy.1)

variable (hn : u ≠ 0) [IsFiniteMeasure μ] (ho : 0 < outerMass μ |u|)
include hn ho

theorem reward_laws
    (hm : AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, |g x| ≤ 1)
    (ν : ProbabilityMeasure ℝ) :
    MapClusterPt ν atTop (countLaw (H.latentReport X ω μ g)) ↔
      ∃ p ∈ Icc (0 : ℝ) 1, pointLaw (Edge.report μ |u| g p) = ν :=
  (h.reward_response hu hn ho hm hb).count_law (h.radial_stable hu hn) h.clock hg ν

theorem average_cost (c : ℝ) :
    MapClusterPt c atTop (mean count (H.latentLoss X ω μ)) ↔
      c ∈ Icc (Edge.cost μ |u| 1) (Edge.cost μ |u| 0) :=
  (((h.cost_response hu hn ho).count_mean (h.radial_stable hu hn) h.clock hg).cluster c).trans
    (cost_range (abs_pos.mpr hn) ho c)

variable (he : 0 < edgeMass μ |u|)
include he

theorem deployment_counts (hp : p ∈ Ioo (0 : ℝ) 1) :
    AllFrequencies count (fun i => H.latentLoss X ω μ i < Edge.cost μ |u| p) :=
  (h.cost_response hu hn ho).count_prices (h.radial_stable hu hn) h.clock hg
    (cost_decreasing (abs_pos.mpr hn) ho he) hp

theorem deployment_curves (F : ℝ → ℝ) :
    NormalRank.CountCurve (H.latentLoss X ω μ) (Edge.cost μ |u|) F ↔
      ∃ r ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
        ∀ p ∈ Ioo (0 : ℝ) 1, F p = NormalRank.cutoff r v p :=
  (h.cost_response hu hn ho).count_curves (h.radial_stable hu hn) h.clock hg
    (cost_decreasing (abs_pos.mpr hn) ho he) F

/-- A non-extreme limiting deployment share for one learner identifies
the limiting report of every other learner sharing the same rank. -/
theorem mixed_rank {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop)
    (hp : p ∈ Icc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hl : Tendsto (fraction count (fun i => H.latentLoss X ω μ i < Edge.cost μ |u| p) ∘ φ)
      atTop (𝓝 v)) :
    Tendsto (H.radialMass u X ω ∘ φ) atTop (𝓝 p) :=
  (h.cost_response hu hn ho).mixed (h.radial_stable hu hn) h.clock hg
    (cost_decreasing (abs_pos.mpr hn) ho he) ht hp hv hl

end StableSignal
end Rati.SLT.DiscountProbe.ProbePlan
