/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PriceDiscrepancy

/-! # The error of a single moving cutoff

Under bounded clock gain, the largest deviation from the logarithmic
frequency tracks the distance to the more distant endpoint. It has
all subsequential limits from one half to one, independently of the
strictly decreasing response used to price the decision.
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
variable {D : ℕ → ℝ → ℝ} {d a b c t : ℝ} {φ : ℕ → ℕ}

def farthest (p : ℝ) := max p (1 - p)

theorem farthest_mem (hp : p ∈ Icc (0 : ℝ) 1) : farthest p ∈ Icc (1 / 2 : ℝ) 1 := by
  refine ⟨?_, max_le hp.2 (sub_le_self _ hp.1)⟩
  unfold farthest
  rcases le_total (1 / 2) p with h | h
  · exact h.trans (le_max_left _ _)
  exact le_max_of_le_right (by linarith only [h])

namespace Response
variable (h : Response w q X f) (hs : Stable T q) (hc : Clock T) (hg : BoundedGain T)
  (hf : StrictAntiOn f (Icc 0 1))
include h hs hc hg hf

theorem discrepancy_along (ht : Tendsto φ atTop atTop) (hr : r ∈ Icc (0 : ℝ) 1)
    (he : Tendsto (q ∘ φ) atTop (𝓝 r)) :
    Tendsto (discrepancy X f ∘ φ) atTop (𝓝 (farthest r)) := by
  let D := fun n => deployment X f (φ n)
  have hb : DenseBound D (farthest r) := by
    intro x y hx hxy hy
    rcases lt_or_ge x r with hl | hl
    · obtain ⟨p, hp, hp'⟩ := exists_between (lt_min hxy hl)
      obtain ⟨hpy, hpr⟩ := lt_min_iff.mp hp'
      have h0 := hx.trans hp.le
      refine ⟨p, ⟨hp, hpy⟩, 1, h.below_price hs hc hg hf ht hr he
        ⟨h0, hpy.le.trans hy⟩ hpr, ?_⟩
      rw [sub_sub_cancel, abs_of_nonneg h0]
      exact hpr.le.trans (le_max_left _ _)
    obtain ⟨p, hp, hp'⟩ := exists_between hxy
    have h1 := hp'.le.trans hy
    refine ⟨p, ⟨hp, hp'⟩, 0, h.above_price hs hc hg hf ht hr he
      ⟨hx.trans hp.le, h1⟩ (hl.trans_lt hp), ?_⟩
    rw [zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr h1)]
    exact (sub_le_sub_left (hl.trans hp.le) _).trans (le_max_right _ _)
  apply hb.tendsto (fun _ => deployment_anti X hf _) (fun _ => deployment_maps X f _)
    (hr.1.trans (le_max_left _ _))
  intro a ha
  -- A price on the longer side can be chosen arbitrarily close to the cutoff.
  rcases le_total (1 - r) r with hl | hl
  · rw [farthest, max_eq_left hl] at ha
    obtain ⟨p, hp, hp'⟩ := exists_between
      (max_lt (show 0 < r by linarith only [hl]) ha)
    obtain ⟨h0, hpa⟩ := max_lt_iff.mp hp
    have h1 : p ∈ Icc (0 : ℝ) 1 := ⟨h0.le, hp'.le.trans hr.2⟩
    refine ⟨p, h1, 1, h.below_price hs hc hg hf ht hr he h1 hp', ?_⟩
    rwa [sub_sub_cancel, abs_of_pos h0]
  rw [farthest, max_eq_right hl] at ha
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min (show r < 1 by linarith only [hl])
    (show r < 1 - a by linarith only [ha]))
  obtain ⟨h1, hpa⟩ := lt_min_iff.mp hp'
  have h0 : p ∈ Icc (0 : ℝ) 1 := ⟨hr.1.trans hp.le, h1.le⟩
  refine ⟨p, h0, 0, h.above_price hs hc hg hf ht hr he h0 hp, ?_⟩
  rw [zero_sub, abs_neg, abs_of_pos (sub_pos.mpr h1)]
  linarith only [hpa]

theorem stable_discrepancy : Response w q (discrepancy X f) farthest := by
  refine ⟨h.weights, h.calibrated, h.unit, by unfold farthest; fun_prop, ?_⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra! hb
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hb
  obtain ⟨r, hr, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
    (x := q ∘ φ) (fun _ => h.unit _)
  have hl := h.discrepancy_along hs hc hg hf (hφ.tendsto_atTop.comp hψ.tendsto_atTop) hr he
  have hy := hl.dist (he.max (he.const_sub 1))
  rw [show max r (1 - r) = farthest r from rfl, dist_self] at hy
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hy _ hε).exists
  exact (hφ' (ψ n)).not_gt hn

theorem stable_errors : MapClusterPt d atTop (discrepancy X f) ↔ d ∈ Icc (1 / 2 : ℝ) 1 := by
  rw [(h.stable_discrepancy hs hc hg hf).cluster]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact farthest_mem hp
  intro hd
  exact ⟨d, ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hd.1, hd.2⟩,
    max_eq_left (by linarith only [hd.1])⟩

end Response
theorem farthest_no_tie (d : ℝ) :
    gaussianReal 0 1 ((farthest ∘ rank) ⁻¹' {d}) = 0 := by
  refine measure_mono_null ?_ (measure_union_null (no_tie d) (no_tie (1 - d)))
  intro x hx
  change max (rank x) (1 - rank x) = d at hx
  rcases le_total (1 - rank x) (rank x) with h | h
  · exact Or.inl ((max_eq_left h).symm.trans hx)
  right
  rw [max_eq_right h] at hx
  change rank x = 1 - d
  linarith only [hx]

theorem farthest_cdf (hd : d ∈ Ioo (1 / 2 : ℝ) 1) :
    (gaussianReal 0 1).real ((farthest ∘ rank) ⁻¹' Iic d) = 2 * d - 1 := by
  have hu : d ∈ Ioo (0 : ℝ) 1 := ⟨by linarith only [hd.1], hd.2⟩
  have hl : 1 - d ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hd.2, sub_lt_self 1 hu.1⟩
  have he : (farthest ∘ rank) ⁻¹' Iic d = rank ⁻¹' Icc (1 - d) d := by
    ext x
    simp only [mem_preimage, Function.comp_apply, farthest, mem_Iic, max_le_iff, mem_Icc]
    exact ⟨fun h => ⟨by linarith only [h.2], h.1⟩, fun h => ⟨h.2, by linarith only [h.1]⟩⟩
  have hs : rank ⁻¹' Iio (1 - d) ⊆ rank ⁻¹' Iic d :=
    preimage_mono (Iio_subset_Iic_self.trans (Iic_subset_Iic.mpr (by linarith only [hd.1])))
  rw [he, ← Iic_sdiff_Iio, preimage_sdiff, measureReal_sdiff hs
    (continuous.measurable measurableSet_Iio), at_most hu, below hl]
  ring

/-- In logarithmic time the error of the ordinary frequency curve
is itself uniformly distributed, on the upper half of the unit interval. -/
theorem Response.farthest_curve (h : Response w q X farthest) :
    TendstoUniformlyOn (fun n d => fraction w (fun i => X i ≤ d) n)
      (fun d => 2 * d - 1) atTop (Icc (1 / 2 : ℝ) 1) := by
  apply QuantileCurve.uniform
  refine ⟨Eventually.of_forall (fun _ => ⟨fun _ _ _ _ hab => fraction_mono h.weights.nonneg
    (fun _ hi => hi.trans hab) _, fun _ _ => fraction_mem h.weights.nonneg _ _⟩),
    fun _ _ _ _ hab => by linarith only [hab], fun d hd =>
      ⟨by linarith only [hd.1], by linarith only [hd.2]⟩, fun y hy => ?_⟩
  have hd : (1 + y) / 2 ∈ Ioo (1 / 2 : ℝ) 1 :=
    ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
  refine ⟨_, Ioo_subset_Icc_self hd, by ring, ?_⟩
  have hh := h.distribution.event h.weights (s := Iic ((1 + y) / 2)) measurableSet_Iic
    (by rw [frontier_Iic, farthest_no_tie])
  rw [farthest_cdf hd] at hh
  exact hh

end Rati.Learning.NormalRank
