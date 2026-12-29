/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankTracking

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
def cutoff (r v t : ℝ) := if t < r then 1 else if r < t then 0 else v

def CountCurve (X : ℕ → ℝ) (f F : ℝ → ℝ) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
    Tendsto (fraction count (fun i => X i < f t) ∘ φ) atTop (𝓝 (F t))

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

theorem mixed (ht : Tendsto φ atTop atTop) (hp : p ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1)
    (hl : Tendsto (fraction count (fun i => X i < f p) ∘ φ) atTop (𝓝 v)) :
    Tendsto (q ∘ φ) atTop (𝓝 p) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra! hb
  obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop hb
  obtain ⟨r, hr, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
    (x := q ∘ φ ∘ σ) (fun _ => h.unit _)
  have hu := ht.comp (hσ.tendsto_atTop.comp hψ.tendsto_atTop)
  have hh := hl.comp (hσ.tendsto_atTop.comp hψ.tendsto_atTop)
  rcases lt_trichotomy p r with hy | hy | hy
  · exact (hv.2.ne (tendsto_nhds_unique hh (h.below_price hs hc hg hf hu hr he hp hy))).elim
  · subst r
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp he _ hε).exists
    exact (hσ' (ψ n)).not_gt hn
  exact (hv.1.ne' (tendsto_nhds_unique hh (h.above_price hs hc hg hf hu hr he hp hy))).elim

theorem at_cutoff (hp : p ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    MapClusterPt (p, v) atTop
      (fun n => (q n, fraction count (fun i => X i < f p) n)) := by
  let J := fun n => (q n, fraction count (fun i => X i < f p) n)
  have hh : IsClosed {v | MapClusterPt (p, v) atTop J} :=
    isClosed_setOfPred_clusterPt.preimage (continuous_const.prodMk continuous_id)
  rw [← closure_Ioo zero_ne_one] at hv
  refine closure_minimal ?_ hh hv
  intro a ha
  obtain ⟨φ, hφ, he⟩ := (((h.count_prices hs hc hg hf hp).cluster a).mpr
    (Ioo_subset_Icc_self ha)).tendsto_subseq
  have ht := hφ.tendsto_atTop
  have hl := h.mixed hs hc hg hf ht (Ioo_subset_Icc_self hp) ha he
  exact MapClusterPt.of_comp ht (hl.prodMk_nhds he).mapClusterPt

/-- The complete family of pointwise limits on the open price range. -/
theorem count_curves (F : ℝ → ℝ) :
    CountCurve X f F ↔ ∃ r ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ Ioo (0 : ℝ) 1, F p = cutoff r v p := by
  constructor
  · rintro ⟨φ, hφ, he⟩
    obtain ⟨r, hr, ψ, hψ, hy⟩ := isCompact_Icc.tendsto_subseq
      (x := q ∘ φ) (fun _ => h.unit _)
    have ht := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    let v := if r ∈ Ioo (0 : ℝ) 1 then F r else 0
    have hv : v ∈ Icc (0 : ℝ) 1 := by
      unfold v
      split
      · next hi =>
        exact isClosed_Icc.mem_of_tendsto (he _ hi)
          (Eventually.of_forall fun i => fraction_mem count_weights.nonneg _ (φ i))
      exact left_mem_Icc.mpr zero_le_one
    refine ⟨r, hr, v, hv, fun p hp => ?_⟩
    have hl := (he p hp).comp hψ.tendsto_atTop
    rcases lt_trichotomy p r with hh | hh | hh
    · rw [cutoff, ite_eq_left hh]
      exact tendsto_nhds_unique hl (h.below_price hs hc hg hf ht hr hy
        (Ioo_subset_Icc_self hp) hh)
    · subst p
      simp [cutoff, v, hp]
    rw [cutoff, ite_eq_right hh.not_gt, ite_eq_left hh]
    exact tendsto_nhds_unique hl (h.above_price hs hc hg hf ht hr hy
      (Ioo_subset_Icc_self hp) hh)
  rintro ⟨r, hr, v, hv, hF⟩
  have hh : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 r) ∧
      (r ∈ Ioo (0 : ℝ) 1 →
        Tendsto (fraction count (fun i => X i < f r) ∘ φ) atTop (𝓝 v)) := by
    by_cases hi : r ∈ Ioo (0 : ℝ) 1
    · obtain ⟨φ, hφ, he⟩ := (h.at_cutoff hs hc hg hf hi hv).tendsto_subseq
      exact ⟨φ, hφ, he.fst_nhds, fun _ => he.snd_nhds⟩
    obtain ⟨φ, hφ, he⟩ := (h.calibrated.cluster h.weights hr).tendsto_subseq
    exact ⟨φ, hφ, he, fun h' => (hi h').elim⟩
  obtain ⟨φ, hφ, he, hv⟩ := hh
  refine ⟨φ, hφ, fun p hp => ?_⟩
  rw [hF _ hp, cutoff]
  rcases lt_trichotomy p r with hh | hh | hh
  · rw [ite_eq_left hh]
    exact h.below_price hs hc hg hf hφ.tendsto_atTop hr he (Ioo_subset_Icc_self hp) hh
  · subst p
    simpa using hv hp
  rw [ite_eq_right hh.not_gt, ite_eq_left hh]
  exact h.above_price hs hc hg hf hφ.tendsto_atTop hr he (Ioo_subset_Icc_self hp) hh

end Response
end Rati.Learning.NormalRank
