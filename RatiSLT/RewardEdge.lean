/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalRanks
import RatiSLT.ProbePrior
import RatiSLT.EdgeApproximation
import RatiSLT.EdgeCost
import Rati.Learning.RankPrices

/-! # When knowing the signal does not settle a reward decision

The edge of the feasible reward region moves in local coordinates.
On one full-measure event, the same rank drives every reward
posterior. The response is a ratio of affine functions. For square
loss it settles exactly when the prior gives the edge no mass,
provided some reward strictly beyond the edge is possible.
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

def latentReport (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (μ : Measure ℝ) (g : ℝ → ℝ) (n : ℕ) :=
  posteriorMean μ ProductModel.unitInterval g (slice (H.signalLikelihood X n ω))

namespace NormalSignal
variable (h : H.NormalSignal u X ω) (hu : |u| < 1) (hn : u ≠ 0)
  [IsFiniteMeasure μ] (ho : 0 < outerMass μ |u|)
include h hu hn ho

theorem reward_response
    (hg : AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, |g x| ≤ 1) :
    NormalRank.Response (H.fisherStep u X ω) (H.radialMass u X ω)
      (H.latentReport X ω μ g) (Edge.report μ |u| g) := by
  refine ⟨h.weights, h.radial_rank hu hn, Fisher.share_mem _ _ hu.le,
    continuous_report ho g, Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [(h.regular hu).posterior_reward hn ho ε hε] with n he
  have ht := he g hg hb
  rw [Fisher.approximation, report_posterior (abs_pos.mpr hn) hg hb] at ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Real.dist_eq]
  exact ht

theorem reward_limit_iff
    (hg : AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, |g x| ≤ 1) (c : ℝ) :
    Tendsto (H.latentReport X ω μ g) atTop (𝓝 c) ↔
      determinant μ |u| g = 0 ∧ Edge.report μ |u| g 0 = c :=
  ((h.reward_response hu hn ho hg hb).converges _).trans (constant_iff ho g c)

theorem cost_response :
    NormalRank.Response (H.fisherStep u X ω) (H.radialMass u X ω)
      (H.latentLoss X ω μ) (Edge.cost μ |u|) :=
  h.reward_response hu hn ho (by fun_prop) (square_bound μ)

theorem cost_cluster (c : ℝ) :
    MapClusterPt c atTop (H.latentLoss X ω μ) ↔
      c ∈ Icc (Edge.cost μ |u| 1) (Edge.cost μ |u| 0) :=
  ((h.cost_response hu hn ho).cluster c).trans (cost_range (abs_pos.mpr hn) ho c)

theorem cost_limit_iff (c : ℝ) :
    Tendsto (H.latentLoss X ω μ) atTop (𝓝 c) ↔
      μ (edge |u| ∩ ProductModel.unitInterval) = 0 ∧ Edge.cost μ |u| 0 = c := by
  rw [(h.cost_response hu hn ho).converges, cost_fixed_iff (abs_pos.mpr hn) ho]
  refine and_congr (not_iff_not.mp ?_) Iff.rfl
  exact (ne_comm.trans (edgeMass_nonneg _ _).lt_iff_ne.symm).trans (edge_pos (abs_pos.mpr hn))

theorem joint_costs [IsFiniteMeasure ν] (ho' : 0 < outerMass ν |u|) (c l : ℝ) :
    MapClusterPt (c, l) atTop (fun n => (H.latentLoss X ω μ n, H.latentLoss X ω ν n)) ↔
      ∃ p ∈ Icc (0 : ℝ) 1, Edge.cost μ |u| p = c ∧ Edge.cost ν |u| p = l := by
  rw [((h.cost_response hu hn ho).joint (h.cost_response hu hn ho')).cluster]
  simp only [Prod.mk.injEq]

variable (he : 0 < edgeMass μ |u|)
include he

theorem deployment_curve :
    TendstoUniformlyOn (fun n p => fraction (H.fisherStep u X ω)
      (fun i => H.latentLoss X ω μ i < Edge.cost μ |u| p) n)
      (fun p => 1 - p) atTop (Icc 0 1) :=
  (h.cost_response hu hn ho).deployment_curve (cost_decreasing (abs_pos.mpr hn) ho he)

theorem switches (hp : p ∈ Ioo (0 : ℝ) 1) :
    (∃ᶠ i in atTop, H.latentLoss X ω μ i < Edge.cost μ |u| p) ∧
    (∃ᶠ i in atTop, Edge.cost μ |u| p < H.latentLoss X ω μ i) :=
  (h.cost_response hu hn ho).switches (cost_decreasing (abs_pos.mpr hn) ho he) hp

end NormalSignal
end Rati.SLT.DiscountProbe.ProbePlan
