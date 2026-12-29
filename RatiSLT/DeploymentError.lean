/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorCurves
import RatiSLT.SignalCounts
import Rati.Learning.ProfileError

/-! # Current posterior rank versus errors in previous deployment frequencies

The comparison is across all prices in the limiting cost range.
Each prior supplies its own prices as functions of a common rank.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
open Fisher Tube
variable {w : ℕ → ℝ}
variable {a β : ℝ}
variable {ι : Type*} {M : ι → Measure ℝ} {F : ℝ → ℝ}
open NormalRank

def deploymentError (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (μ : Measure ℝ) :=
  discrepancy (H.latentLoss X ω μ) (Edge.cost μ |u|)

namespace StableSignal
variable (h : H.StableSignal u X ω) (hu : |u| < 1) (hn : u ≠ 0)
include h hu hn

section
variable [IsFiniteMeasure μ] (ho : 0 < outerMass μ |u|) (he : 0 < edgeMass μ |u|)
  (hg : BoundedGain (fun i => H.timePath X i ω))
include ho he

omit he in
theorem error_report :
    MapClusterPt (c, d) atTop (fun n => (H.latentLoss X ω μ n, H.deploymentError u X ω μ n)) ↔
      ∃ p ∈ Icc (0 : ℝ) 1, Edge.cost μ |u| p = c ∧
        MapClusterPt (p, d) atTop (fun n => (H.radialMass u X ω n, H.deploymentError u X ω μ n)) :=
  (h.cost_response hu hn ho).joint_report

theorem full_errors (hz : PrefixSupport (H.fisherScore u X ω)) :
    MapClusterPt (p, d) atTop (fun n => (H.radialMass u X ω n, H.deploymentError u X ω μ n)) ↔
      p ∈ Icc (0 : ℝ) 1 ∧ d ∈ Icc (0 : ℝ) 1 :=
  (h.cost_response hu hn ho).error_square (h.radial_stable hu hn) h.clock
    (cost_decreasing (abs_pos.mpr hn) ho he) (oriented_profile hz) (h.oriented_rank hu hn)

include hg

theorem slow_errors :
    MapClusterPt (p, d) atTop (fun n => (H.radialMass u X ω n, H.deploymentError u X ω μ n)) ↔
      p ∈ Icc (0 : ℝ) 1 ∧ d = farthest p :=
  (h.cost_response hu hn ho).error_graph (h.radial_stable hu hn) h.clock
    (cost_decreasing (abs_pos.mpr hn) ho he) hg

theorem slow_error_response :
    Response (H.fisherStep u X ω) (H.radialMass u X ω)
      (H.deploymentError u X ω μ) farthest :=
  (h.cost_response hu hn ho).stable_discrepancy (h.radial_stable hu hn) h.clock hg
    (cost_decreasing (abs_pos.mpr hn) ho he)

theorem slow_error_frequencies :
    TendstoUniformlyOn (fun n t =>
      fraction (H.fisherStep u X ω) (fun i => H.deploymentError u X ω μ i ≤ t) n)
      (fun t => 2 * t - 1) atTop (Icc (1 / 2 : ℝ) 1) :=
  (h.slow_error_response hu hn ho he hg).farthest_curve

end

variable [Countable ι] [Nonempty ι] [∀ i, IsFiniteMeasure (M i)]
  (hz : PrefixSupport (H.fisherScore u X ω)) (hp : p ∈ Icc (0 : ℝ) 1)
  (ho : ∀ i, 0 < outerMass (M i) |u|) (he : ∀ i, 0 < edgeMass (M i) |u|)
include hz hp ho he

theorem common_errors (hd : d ∈ Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (H.radialMass u X ω ∘ φ) atTop (𝓝 p) ∧
      ∀ i, Tendsto (H.latentLoss X ω (M i) ∘ φ) atTop (𝓝 (Edge.cost (M i) |u| p)) ∧
        Tendsto (H.deploymentError u X ω (M i) ∘ φ) atTop (𝓝 d) :=
  errors_at_rank (A := fun i => H.latentLoss X ω (M i)) (g := fun i => Edge.cost (M i) |u|)
    (oriented_profile hz) (h.radial_stable hu hn) h.clock hp hd
    (fun i => h.cost_response hu hn (ho i))
    (fun i => cost_decreasing (abs_pos.mpr hn) (ho i) (he i)) (h.oriented_rank hu hn)

theorem current_and_past (hF : PriceShares F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (H.radialMass u X ω ∘ φ) atTop (𝓝 p) ∧
      ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1,
        Tendsto (fraction count (fun j => H.latentLoss X ω (M i) j < Edge.cost (M i) |u| t)
          ∘ φ) atTop (𝓝 (F t)) ∧
        Tendsto (fraction count (fun j => H.latentLoss X ω (M i) j ≤ Edge.cost (M i) |u| t)
          ∘ φ) atTop (𝓝 (F t)) :=
  prices_at_rank (A := fun i => H.latentLoss X ω (M i)) (g := fun i => Edge.cost (M i) |u|)
    (oriented_profile hz) (h.radial_stable hu hn) h.clock hp
    (fun i => h.cost_response hu hn (ho i))
    (fun i => cost_decreasing (abs_pos.mpr hn) (ho i) (he i)) (h.oriented_rank hu hn) hF

end StableSignal
end Rati.SLT.DiscountProbe.ProbePlan
