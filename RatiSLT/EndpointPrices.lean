/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TrackingMixtures
import Rati.Learning.TrackedPrices

/-! # Weighted prices at the outer radius

Use the same price comparison at each sample size. For any payoff
distinguishing the two endpoints, the limiting curve of acceptance
frequencies on the open range is a single step. Its height at the
jump is arbitrary. Every nonconstant pair of endpoint values is allowed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation Rati.Learning.Tube
open MeasureTheory Filter Set Real
open scoped Topology

variable {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {u : ℝ}
  {w U V : ℕ → ℝ}
open ProductModel ProductModel.Edge SignRule
variable {μ : Measure ℝ} {g : ℝ → ℝ} {r a b c ε t : ℝ} {j n : ℕ}
  {A : Blocks}
variable {ν : Measure ℝ} {φ : ℕ → ℕ} {D : EndpointPrior μ longWindow}
open NormalRank
variable {v p : ℝ}
namespace EndpointPrior
variable (D : EndpointPrior μ longWindow) (h : H.SignalPath u X ω) (hu : |u| ≤ 1)
  [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) (hr : priorRadius μ ≤ |u|)
  (hd : D.Gradual)
include h hu hμ hr hd

theorem tracks_prices (hw : H.DecisionWeights X ω w) (hg : Continuous g)
    (hne : g (priorRadius μ) ≠ g (-priorRadius μ)) :
    let Y := H.latentReport X ω (D.rule.prior μ) g
    TracksPrices w Y (fun p i => p < Y i) (min (g (-priorRadius μ)) (g (priorRadius μ)))
      (max (g (-priorRadius μ)) (g (priorRadius μ))) := by
  obtain ⟨M, hM⟩ := latent_bounded ((D.rule.normalized μ).trans_ne hμ) H X ω hg
  obtain ⟨T, hT, hc, hh⟩ := hw
  refine TracksPrices.of_blocks hc.toWeights hc.bounded ⟨_, _, hM⟩
    (D.range_cluster h hu hr hμ hg) ?_
  intro φ c hφ he
  obtain ⟨A, rfl, ha⟩ := D.tracks_report h hu hμ hr hd hg hne hφ he
  refine ⟨A, rfl, ha.dominates ?_, ?_⟩
  · exact ⟨T, hT, hc, hh⟩
  rw [tendsto_nhds_unique he (ha.current hg)]
  exact ha.near _ hg

theorem signed_prices (hp : 0 < priorRadius μ) (hw : H.DecisionWeights X ω w) :
    let Y := H.latentReport X ω (D.rule.prior μ) id
    TracksPrices w Y (fun p i => p < Y i) (-priorRadius μ) (priorRadius μ) := by
  simpa only [id_eq, min_eq_left (neg_le_self hp.le), max_eq_right (neg_le_self hp.le)]
    using D.tracks_prices h hu hμ hr hd hw continuous_id (neg_lt_self hp).ne'

end EndpointPrior
end Rati.SLT.DiscountProbe.ProbePlan
