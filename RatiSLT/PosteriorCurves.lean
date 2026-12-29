/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalProfile
import Rati.Learning.RankProfiles

/-! # Posterior price curves from score profiles

Price is indexed by the radial posterior rank. At a negative signal,
the orientation of the Fisher score reverses. The deployment result
holds for either sign and for simultaneous changes of the reward prior.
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
variable {w : ℕ → ℝ}
variable {a β : ℝ}
variable {ι : Type*} {M : ι → Measure ℝ} {F : ℝ → ℝ}

def orientedScore (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  if u < 0 then -H.fisherScore u X ω i else H.fisherScore u X ω i

theorem oriented_profile (hz : PrefixSupport (H.fisherScore u X ω)) :
    PrefixSupport (H.orientedScore u X ω) := by
  unfold orientedScore
  by_cases hn : u < 0
  · simpa only [ite_eq_left hn] using hz.neg
  simpa only [ite_eq_right hn] using hz

namespace NormalSignal
variable (h : H.NormalSignal u X ω) (hu : |u| < 1) (hn : u ≠ 0)
include h hu hn

theorem oriented_rank :
    Tendsto (fun i => H.radialMass u X ω i - NormalRank.rank (-H.orientedScore u X ω i))
      atTop (𝓝 0) := by
  unfold radialMass
  rcases hn.lt_or_gt with hs | hs
  · simp only [orientedScore, ite_eq_left hs, neg_neg, abs_of_neg hs]
    exact (h.regular hu).left_edge (LocalPrior.flat _) hs
  simp only [orientedScore, ite_eq_right hs.not_gt, abs_of_pos hs]
  exact (h.regular hu).right_edge (LocalPrior.flat _) hs

variable (hz : PrefixSupport (H.fisherScore u X ω))
include hz

theorem full_deployment [IsFiniteMeasure μ]
    (ho : 0 < outerMass μ |u|) (he : 0 < edgeMass μ |u|) :
    NormalRank.CountCurve (H.latentLoss X ω μ) (Edge.cost μ |u|) F ↔
      NormalRank.PriceShares F :=
  (h.cost_response hu hn ho).full_curves (oriented_profile hz)
    (cost_decreasing (abs_pos.mpr hn) ho he) (h.oriented_rank hu hn)

theorem common_deployment [Countable ι] [∀ i, IsFiniteMeasure (M i)]
    (ho : ∀ i, 0 < outerMass (M i) |u|) (he : ∀ i, 0 < edgeMass (M i) |u|)
    (hF : NormalRank.PriceShares F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1,
      Tendsto (fraction count (fun j => H.latentLoss X ω (M i) j < Edge.cost (M i) |u| p)
        ∘ φ) atTop (𝓝 (F p)) ∧
      Tendsto (fraction count (fun j => H.latentLoss X ω (M i) j ≤ Edge.cost (M i) |u| p)
        ∘ φ) atTop (𝓝 (F p)) :=
  NormalRank.simultaneous_prices (A := fun i => H.latentLoss X ω (M i))
    (g := fun i => Edge.cost (M i) |u|) (oriented_profile hz)
    (fun i => h.cost_response hu hn (ho i))
    (fun i => cost_decreasing (abs_pos.mpr hn) (ho i) (he i)) (h.oriented_rank hu hn) hF

end NormalSignal
end Rati.SLT.DiscountProbe.ProbePlan
