/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ClockWeights

/-! # Frequency oscillations for decisions from approximate reports -/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w T Z : ℕ → ℝ} {p : ℕ → Prop} {i k n : ℕ} {x y z ε δ : ℝ}
open Tube

variable {E : Type*} [PseudoMetricSpace E] {Y : ℕ → E} {G : ℝ → E}
  {A : ℕ → ℝ} {f : ℝ → ℝ}

theorem StableAt.event (hf : Continuous G)
    (he : Tendsto (fun i => dist (Y i) (G (Z i))) atTop (𝓝 0))
    {s : Set E} (hs : s ∈ 𝓝 (G z)) : StableAt Z (fun i => Y i ∈ s) z := by
  obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨δ, hd, hu⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z)) _ (half_pos hε)
  refine ⟨δ, hd, ?_⟩
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε))] with i hi h
  rw [← Real.dist_eq] at h
  apply hh
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt (dist_triangle _ (G (Z i)) _) (add_halves ε ▸
    add_lt_add hi (hu h))

theorem StableAt.lt (hf : Continuous f)
    (he : Tendsto (fun i => A i - f (Z i)) atTop (𝓝 0)) (hx : f z < x) :
    StableAt Z (fun i => A i < x) z := by
  refine StableAt.event (Y := A) hf ?_ (gt_mem_nhds hx)
  simpa only [Real.dist_eq, abs_zero] using he.abs

theorem StableAt.gt (hf : Continuous f)
    (he : Tendsto (fun i => A i - f (Z i)) atTop (𝓝 0)) (hx : x < f z) :
    StableAt Z (fun i => x < A i) z := by
  refine StableAt.event (Y := A) hf ?_ (lt_mem_nhds hx)
  simpa only [Real.dist_eq, abs_zero] using he.abs

theorem ClockWeights.event (hw : ClockWeights T w) (hc : Clock T)
    (hz : ∀ z, Windows Z T z) (hf : Continuous G)
    (he : Tendsto (fun i => dist (Y i) (G (Z i))) atTop (𝓝 0))
    {s : Set E} (hs : s ∈ 𝓝 (G x)) (hs' : sᶜ ∈ 𝓝 (G y)) :
    AllFrequencies w (fun i => Y i ∈ s) :=
  hw.frequencies hc hz (StableAt.event hf he hs) (StableAt.event hf he hs')

theorem ClockWeights.threshold (hw : ClockWeights T w) (hc : Clock T)
    (hz : ∀ z, Windows Z T z) (hf : Continuous f)
    (he : Tendsto (fun i => A i - f (Z i)) atTop (𝓝 0)) (hx : f x < z) (hy : z < f y) :
    AllFrequencies w (fun i => A i < z) :=
  hw.frequencies hc hz (StableAt.lt hf he hx)
    ((StableAt.gt hf he hy).mono fun _ h => h.not_ge ∘ le_of_lt)

end Rati.Learning.Occupation
