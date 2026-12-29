/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CommonCutoffs
import RatiSLT.EndpointHistory

/-! # Signed decisions on a single growing history

Collect the consequences for the learner with the new prior.
The description uses the prior itself and its radius. A consumer
can use it without referring to the construction by bands.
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

/-- Price and payoff limits on the same history. -/
structure EndpointDynamics (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (ν : Measure ℝ) (r : ℝ) : Prop where
  interior : ∀ n, H.latentReport X ω ν id n ∈ Ioo (-r) r
  prices : ∀ {w}, H.DecisionWeights X ω w →
    let Y := H.latentReport X ω ν id
    TracksPrices w Y (fun p i => p < Y i) (-r) r
  tracks : ∀ {φ : ℕ → ℕ} {c}, StrictMono φ →
    Tendsto (H.latentReport X ω ν id ∘ φ) atTop (𝓝 c) →
      ∃ A : Blocks, A.finish = φ ∧ H.TracksMixture X ω ν r ((c + r) / (2 * r)) A
  deviation : ∀ {w}, H.DecisionWeights X ω w → ∀ g : ℝ → ℝ, Continuous g →
    let Y := H.latentReport X ω ν g
    Tendsto (fun n => mean w (fun i => dist (Y i) (Y n)) n) atTop (𝓝 0)
  common : ∀ {c v}, c ∈ Ioo (-r) r → v = 0 ∨ v = 1 →
    let Y := H.latentReport X ω ν id
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Y ∘ φ) atTop (𝓝 c) ∧
      ∀ w, H.DecisionWeights X ω w → ∀ p,
        Tendsto (fraction w (fun i => p < Y i) ∘ φ) atTop (𝓝 (cutoff c v p))

theorem EndpointPrior.dynamics (D : EndpointPrior μ longWindow)
    (h : H.SignalPath u X ω) (hu : |u| ≤ 1) [IsFiniteMeasure μ]
    (hμ : μ ProductModel.unitInterval ≠ 0) (hr : priorRadius μ ≤ |u|) (hd : D.Gradual)
    (hp : 0 < priorRadius μ) :
    H.EndpointDynamics X ω (D.rule.prior μ) (priorRadius μ) := by
  refine ⟨D.signed_interior h hu hr hμ hp, fun hw => D.signed_prices h hu hμ hr hd hp hw,
    fun hφ he => D.tracks_signed h hu hμ hr hd hp hφ he,
    fun hw _ hg => D.deviation h hu hμ hr hd hw hg, fun hc hv => ?_⟩
  refine D.common_cutoff h hu hμ hr continuous_id ?_ hv
  simpa only [id_eq, min_eq_left (neg_le_self hp.le), max_eq_right (neg_le_self hp.le)] using hc

namespace EndpointDynamics
variable (h : H.EndpointDynamics X ω ν r)
include h

theorem signed_curves (hw : H.DecisionWeights X ω w) (F : ℝ → ℝ) :
    PriceCurve w (fun p i => p < H.latentReport X ω ν id i) univ F ↔
      (∀ p ≤ -r, F p = 1) ∧ (∀ p ≥ r, F p = 0) ∧
      ∃ c ∈ Icc (-r) r, ∃ v ∈ Icc (0 : ℝ) 1, ∀ p ∈ Ioo (-r) r, F p = cutoff c v p :=
  (h.prices hw).all_prices
    (fun _ hl i => hl.trans_lt (h.interior i).1)
    (fun _ hl i => ((h.interior i).2.trans_le hl).not_gt) F

/-- One nontrivial share forces a specific joint limit under *all*
qualifying weight sequences, including weights other than the one
used to observe the share. -/
theorem mixed_share (hw : H.DecisionWeights X ω w) (hc : c ∈ Icc (-r) r)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hφ : StrictMono φ)
    (he : Tendsto (fraction w (fun i => c < H.latentReport X ω ν id i) ∘ φ) atTop (𝓝 v)) :
    ∃ A : Blocks, A.finish = φ ∧ H.TracksMixture X ω ν r ((c + r) / (2 * r)) A :=
  h.tracks hφ ((h.prices hw).mixed hφ.tendsto_atTop hc hv he)

theorem curve_history (hw : H.DecisionWeights X ω w) (hc : c ∈ Icc (-r) r)
    (hφ : StrictMono φ) (he : ∀ p ∈ Ioo (-r) r,
      Tendsto (fraction w (fun i => p < H.latentReport X ω ν id i) ∘ φ)
        atTop (𝓝 (cutoff c v p))) :
    ∃ A : Blocks, A.finish = φ ∧ H.TracksMixture X ω ν r ((c + r) / (2 * r)) A :=
  h.tracks hφ ((h.prices hw).recovers hφ.tendsto_atTop hc he)

end EndpointDynamics
end Rati.SLT.DiscountProbe.ProbePlan
