/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OccupationSupport
import Rati.Learning.QuantileCurve

/-! # Gaussian ranks and the uniform distribution

Evaluating the standard normal distribution function at a
standard normal observation gives an exact uniform rank. Both
orientations of the score will be used for one-sided decisions.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}

local instance : NullSingletonClass (gaussianReal 0 1) :=
  nullSingletonClass_gaussianReal one_ne_zero

def rank (x : ℝ) := (gaussianReal 0 1).real (Iic x)

theorem strict : StrictMono rank := by
  intro a b hab
  have ht : 0 < gaussianReal 0 1 (Ioc a b) := by
    refine pos_iff_ne_zero.mpr fun he => ?_
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero he
    rw [Real.volume_Ioc] at hv
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hv
  rw [rank, rank, ← sub_pos,
    ← measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic, Iic_sdiff_Iic]
  exact ENNReal.toReal_pos ht.ne' (measure_ne_top _ _)

theorem mem (x : ℝ) : rank x ∈ Ioo (0 : ℝ) 1 := by
  have hu : rank (x + 1) ≤ 1 := measureReal_le_one
  exact ⟨lt_of_le_of_lt measureReal_nonneg (strict (sub_one_lt x)),
    lt_of_lt_of_le (strict (lt_add_one x)) hu⟩

theorem continuous : Continuous rank := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have ht : ∀ᵐ z ∂gaussianReal 0 1, z ≠ t := by
    rw [ae_iff]
    simp
  have he := tendsto_integral_filter_of_dominated_convergence (l := 𝓝 t)
    (μ := gaussianReal 0 1) (F := fun x => (Iic x).indicator (1 : ℝ → ℝ))
    (f := (Iic t).indicator (1 : ℝ → ℝ)) (fun _ => 1)
    (Eventually.of_forall fun _ =>
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable)
    (Eventually.of_forall fun x => ae_of_all _ fun z => by
      by_cases h : z ∈ Iic x
      · simp [h]
      simp [h]) (integrable_const _) (by
      filter_upwards [ht] with z hz
      refine tendsto_const_nhds.congr' ?_
      rcases hz.lt_or_gt with h | h
      · filter_upwards [lt_mem_nhds h] with x hx
        rw [indicator_of_mem (mem_Iic.mpr h.le), indicator_of_mem (mem_Iic.mpr hx.le)]
      filter_upwards [gt_mem_nhds h] with x hx
      rw [indicator_of_notMem (notMem_Iic.mpr h), indicator_of_notMem (notMem_Iic.mpr hx)])
  simp only [integral_indicator_one measurableSet_Iic] at he
  exact he

theorem upper (x : ℝ) : (gaussianReal 0 1).real (Ici x) = 1 - rank x := by
  rw [← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic, measureReal_compl measurableSet_Iic,
    probReal_univ, rank]

theorem neg (x : ℝ) : rank (-x) = 1 - rank x := by
  have he : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hh : (gaussianReal 0 1).real (Iic (-x)) =
      ((gaussianReal 0 1).map (fun z => -z)).real (Iic (-x)) := by rw [he]
  rw [rank, hh, measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic,
    show (fun z : ℝ => -z) ⁻¹' Iic (-x) = Ici x by ext; simp]
  exact upper _

theorem top : Tendsto rank atTop (𝓝 1) := by
  have hh := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) univ)).comp
    (tendsto_measure_Iic_atTop _)
  rw [measure_univ, ENNReal.toReal_one] at hh
  exact hh

theorem bot : Tendsto rank atBot (𝓝 0) := by
  have hh := (top.comp tendsto_neg_atBot_atTop).const_sub 1
  rw [sub_self] at hh
  exact hh.congr fun x => by rw [Function.comp_apply, neg, sub_sub_cancel]

theorem onto (hp : p ∈ Ioo (0 : ℝ) 1) : ∃ x, rank x = p := by
  obtain ⟨x, hx⟩ := (bot.eventually (gt_mem_nhds hp.1)).exists
  obtain ⟨y, hy⟩ := (top.eventually (lt_mem_nhds hp.2)).exists
  exact intermediate_value_univ x y continuous ⟨hx.le, hy.le⟩

theorem no_tie (p : ℝ) : gaussianReal 0 1 (rank ⁻¹' {p}) = 0 := by
  by_cases hp : ∃ x, rank x = p
  · obtain ⟨x, rfl⟩ := hp
    have he : rank ⁻¹' {rank x} = {x} := by ext; simp [strict.injective.eq_iff]
    rw [he, measure_singleton]
  have he : rank ⁻¹' {p} = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hp ⟨x, hx⟩
  rw [he, measure_empty]

theorem below (hp : p ∈ Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).real (rank ⁻¹' Iio p) = p := by
  obtain ⟨x, rfl⟩ := onto hp
  have he : rank ⁻¹' Iio (rank x) = Iio x := by ext; simp [strict.lt_iff_lt]
  rw [he, measureReal_congr Iio_ae_eq_Iic, rank]

theorem at_most (hp : p ∈ Ioo (0 : ℝ) 1) :
    (gaussianReal 0 1).real (rank ⁻¹' Iic p) = p := by
  obtain ⟨x, rfl⟩ := onto hp
  have he : rank ⁻¹' Iic (rank x) = Iic x := by ext; simp [strict.le_iff_le]
  rw [he, rank]

end Rati.Learning.NormalRank
