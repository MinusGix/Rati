/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ClockWindows
import Rati.Learning.RankResponse

/-! # Frequencies at thresholds of a posterior rank

A long run near each standardized score supplies one near each
interior rank. Every decision that is locally constant with opposite
outcomes near two such ranks has all subsequential frequencies.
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
variable {T Z : ℕ → ℝ} {l r : ℝ}

def Runs (q T : ℕ → ℝ) := ∀ p ∈ Ioo (0 : ℝ) 1, Windows q T p

theorem runs (hc : Clock T) (hz : ∀ z, Windows Z T z)
    (he : Tendsto (fun i => q i - rank (Z i)) atTop (𝓝 0)) : Runs q T := by
  intro p hp
  obtain ⟨x, rfl⟩ := onto hp
  exact (hz x).transfer hc continuous.continuousAt he

theorem reverse_runs (hc : Clock T) (hz : ∀ z, Windows Z T z)
    (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) : Runs q T := by
  intro p hp
  obtain ⟨x, rfl⟩ := onto hp
  have hh := (hz (-x)).transfer hc (continuous.comp continuous_neg).continuousAt he
  rwa [Function.comp_apply, neg_neg] at hh

namespace Runs
variable (h : Runs q T) (hc : Clock T)
include h hc

theorem response {W : ℕ → ℝ} (hf : Response W q X f) (hp : p ∈ Ioo (0 : ℝ) 1) :
    Windows X T (f p) := by
  apply (h p hp).transfer hc (hf.cont.continuousAt (Icc_mem_nhds hp.1 hp.2))
  exact squeeze_zero_norm (fun _ => (dist_eq_norm _ _).ge) hf.error

variable (hw : ClockWeights T w)
include hw

theorem event {s : Set ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (h₁ : s ∈ 𝓝 l) (h₂ : sᶜ ∈ 𝓝 r) : AllFrequencies w (fun i => q i ∈ s) := by
  have he : Tendsto (fun i => dist (q i) (id (q i))) atTop (𝓝 0) := by simp
  exact hw.two_windows hc (h l hl) (h r hr)
    (StableAt.event continuous_id he h₁) (StableAt.event continuous_id he h₂)

theorem coverage (hl : 0 < l) (hr : r ≤ 1) (hle : l < r) :
    AllFrequencies w (fun i => q i ∈ Icc l r) := by
  obtain ⟨x, hx, hx'⟩ := exists_between hle
  obtain ⟨y, hy, hy'⟩ := exists_between hl
  exact h.event hc hw ⟨hl.trans hx, hx'.trans_le hr⟩ ⟨hy, hy'.trans (hle.trans_le hr)⟩
    (Icc_mem_nhds hx hx') ((gt_mem_nhds hy').mono fun _ h' hs => h'.not_ge hs.1)

theorem deploy {W : ℕ → ℝ} (hX : Response W q X f)
    (hf : StrictAntiOn f (Icc 0 1)) (hp : p ∈ Ioo (0 : ℝ) 1) :
    AllFrequencies w (fun i => X i < f p) := by
  obtain ⟨x, hx, hx'⟩ := exists_between hp.1
  obtain ⟨y, hy, hy'⟩ := exists_between hp.2
  have hl : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, hx'.trans hp.2⟩
  have hr : y ∈ Ioo (0 : ℝ) 1 := ⟨hp.1.trans hy, hy'⟩
  have he : Tendsto (fun i => X i - id (X i)) atTop (𝓝 0) := by simp
  have hu := hf (Ioo_subset_Icc_self hp) (Ioo_subset_Icc_self hr) hy
  have hv := hf (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hp) hx'
  exact hw.two_windows hc (h.response hc hX hr) (h.response hc hX hl)
    (StableAt.lt continuous_id he hu)
    ((StableAt.gt continuous_id he hv).mono fun _ h' => h'.not_gt)

end Runs
end Rati.Learning.NormalRank
