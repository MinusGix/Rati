/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankTracking
import Rati.Learning.TrackedPrices

/-! # A single moving cutoff for all deployment decisions

A decreasing response to a stable rank has a step function as its
ordinary limiting price curve along any convergent subsequence.
Every height at the jump can occur. A nontrivial limiting frequency
at a fixed price forces the current report to converge to that price.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}
open Occupation

variable {w X Y : ℕ → ℝ}
variable {q : ℕ → ℝ} {f : ℝ → ℝ}
open Tube
variable {T : ℕ → ℝ} {r v : ℝ} {φ : ℕ → ℕ}

/-- Price is indexed by a decreasing function of t. -/
def CountCurve (X : ℕ → ℝ) (f F : ℝ → ℝ) :=
  PriceCurve count (fun t i => X i < f t) (Ioo (0 : ℝ) 1) F

namespace Response
variable (h : Response w q X f) (hs : Stable T q) (hc : Clock T) (hg : BoundedGain T)
  (hf : StrictAntiOn f (Icc 0 1))
include h hs hc hg hf

theorem below_price (ht : Tendsto φ atTop atTop) (hr : r ∈ Icc (0 : ℝ) 1)
    (he : Tendsto (q ∘ φ) atTop (𝓝 r)) (hp : p ∈ Icc (0 : ℝ) 1) (hl : p < r) :
    Tendsto (fraction count (fun i => X i < f p) ∘ φ) atTop (𝓝 1) :=
  (h.stable hs).on hc hg (P := fun x => x < f p) ht (h.along ht hr he)
    (gt_mem_nhds (hf hp hr hl))

theorem above_price (ht : Tendsto φ atTop atTop) (hr : r ∈ Icc (0 : ℝ) 1)
    (he : Tendsto (q ∘ φ) atTop (𝓝 r)) (hp : p ∈ Icc (0 : ℝ) 1) (hl : r < p) :
    Tendsto (fraction count (fun i => X i < f p) ∘ φ) atTop (𝓝 0) :=
  (h.stable hs).off hc hg (P := fun x => x < f p) ht (h.along ht hr he)
    ((lt_mem_nhds (hf hr hp hl)).mono fun _ hx => hx.not_gt)

theorem tracks_prices : TracksPrices count q (fun t i => X i < f t) 0 1 := by
  have hr {φ : ℕ → ℕ} (hφ : StrictMono φ) {r : ℝ} (he : Tendsto (q ∘ φ) atTop (𝓝 r)) :
      r ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto he (Eventually.of_forall fun _ => h.unit _)
  refine ⟨count_weights, fun _ => le_rfl, ⟨_, _, h.unit⟩, fun r =>
    ⟨fun h' => ?_, h.calibrated.cluster h.weights⟩, fun hφ he =>
    h.below_price hs hc hg hf hφ.tendsto_atTop (hr hφ he) he, fun hφ he =>
    h.above_price hs hc hg hf hφ.tendsto_atTop (hr hφ he) he⟩
  obtain ⟨φ, hφ, he⟩ := h'.tendsto_subseq
  exact hr hφ he

theorem mixed (ht : Tendsto φ atTop atTop) (hp : p ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1)
    (hl : Tendsto (fraction count (fun i => X i < f p) ∘ φ) atTop (𝓝 v)) :
    Tendsto (q ∘ φ) atTop (𝓝 p) :=
  (h.tracks_prices hs hc hg hf).mixed ht hp hv hl

theorem at_cutoff (hp : p ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    MapClusterPt (p, v) atTop
      (fun n => (q n, fraction count (fun i => X i < f p) n)) :=
  (h.tracks_prices hs hc hg hf).at_cutoff hp hv

/-- The complete family of pointwise limits on the open price range. -/
theorem count_curves (F : ℝ → ℝ) :
    CountCurve X f F ↔ ∃ r ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ Ioo (0 : ℝ) 1, F p = cutoff r v p :=
  (h.tracks_prices hs hc hg hf).curves F

end Response
end Rati.Learning.NormalRank
