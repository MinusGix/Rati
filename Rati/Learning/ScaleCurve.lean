/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CalibrationCurve
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Calibration from increasing positive scales

Normalize by the value at zero. This gives uniform control of
reciprocals on a noncompact range and allows inversion even at infinity.
-/

noncomputable section
namespace Rati.Learning
open Filter Set
open scoped Topology

variable {ι : Type*}

structure ScaleCurve (L : Filter ι) (F : ι → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  mono : ∀ i, MonotoneOn (F i) (Ici 0)
  positive : ∀ i, 0 < F i 0
  pointwise : ∀ x ≥ 0, Tendsto (fun i => F i x) L (𝓝 (f x))
  strict : StrictMonoOn f (Ici 0)
  base : 0 < f 0
  continuous : ContinuousOn f (Ici 0)
  unbounded : Tendsto f atTop atTop

namespace ScaleCurve

variable {L : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}

def normalize (f : ℝ → ℝ) (x : ℝ) := 1 - f 0 / f x

theorem pos (h : ScaleCurve L F f) (hx : 0 ≤ x) : 0 < f x :=
  h.base.trans_le (h.strict.monotoneOn (self_mem_Ici) hx hx)

theorem pos_at (h : ScaleCurve L F f) (i : ι) (hx : 0 ≤ x) : 0 < F i x :=
  (h.positive i).trans_le (h.mono i self_mem_Ici hx hx)

theorem calibration (h : ScaleCurve L F f) :
    CalibrationCurve L (fun i => normalize (F i)) (normalize f) := by
  have hr : MapsTo (normalize f) (Ici 0) (Ico 0 1) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ((div_le_one (h.pos ht)).mpr
      (h.strict.monotoneOn self_mem_Ici ht ht)), sub_lt_self _ (div_pos h.base (h.pos ht))⟩
  refine ⟨?_, ?_, ?_, ?_, hr, ?_⟩
  · intro i a ha b hb hab
    exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (h.positive i).le
      (h.pos_at i ha) (h.mono i ha hb hab))
  · intro i t ht
    exact ⟨sub_nonneg.mpr ((div_le_one (h.pos_at i ht)).mpr (h.mono i self_mem_Ici ht ht)),
      sub_le_self _ (div_pos (h.positive i) (h.pos_at i ht)).le⟩
  · intro t ht
    exact ((h.pointwise _ le_rfl).div (h.pointwise _ ht) (h.pos ht).ne').const_sub 1
  · intro a ha b hb hab
    exact sub_lt_sub_left (div_lt_div_of_pos_left h.base (h.pos ha) (h.strict ha hb hab)) 1
  intro y hy
  have hc : ContinuousOn (normalize f) (Ici 0) :=
    continuousOn_const.sub (continuousOn_const.div h.continuous fun _ ht => (h.pos ht).ne')
  have ht : Tendsto (normalize f) atTop (𝓝 1) := by
    unfold normalize
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := f 0)).div_atTop h.unbounded).const_sub 1
  obtain ⟨b, hb, hby⟩ := ((eventually_ge_atTop 0).and (ht.eventually (lt_mem_nhds hy.2))).exists
  have hz : normalize f 0 = 0 := by rw [normalize, div_self h.base.ne', sub_self]
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hb (hc.mono Icc_subset_Ici_self)
    (show y ∈ Icc (normalize f 0) (normalize f b) from
      ⟨hz.trans_le hy.1.le, (show y < normalize f b from hby).le⟩)
  exact ⟨a, ha.1, he⟩

variable {a : ι → ℝ}

theorem reciprocal_iff (h : ScaleCurve L F f) (t : ℝ) :
    Tendsto (fun i => (F i (a i))⁻¹) L (𝓝 t) ↔
    Tendsto (fun i => normalize (F i) (a i)) L (𝓝 (1 - f 0 * t)) := by
  constructor
  · intro hl
    simpa only [normalize, div_eq_mul_inv, Pi.mul_apply] using
      ((h.pointwise 0 le_rfl).mul hl).const_sub 1
  intro hl
  have hi := (hl.const_sub 1).div (h.pointwise 0 le_rfl) h.base.ne'
  rw [sub_sub_cancel, mul_div_cancel_left₀ _ h.base.ne'] at hi
  refine hi.congr fun i => ?_
  rw [Pi.div_apply, normalize, sub_sub_cancel, div_eq_mul_inv (F i 0),
    mul_div_cancel_left₀ _ (h.positive i).ne']

theorem finite_iff (h : ScaleCurve L F f) (ha : ∀ᶠ i in L, 0 ≤ a i) (hx : 0 ≤ x) :
    Tendsto (fun i => (F i (a i))⁻¹) L (𝓝 (f x)⁻¹) ↔ Tendsto a L (𝓝 x) := by
  rw [h.reciprocal_iff, ← div_eq_mul_inv]
  exact h.calibration.finite_iff ha hx

theorem zero_iff (h : ScaleCurve L F f) (ha : ∀ᶠ i in L, 0 ≤ a i) :
    Tendsto (fun i => (F i (a i))⁻¹) L (𝓝 0) ↔ Tendsto a L atTop := by
  rw [h.reciprocal_iff, mul_zero, sub_zero]
  exact h.calibration.one_iff ha


theorem uniform (h : ScaleCurve L F f) :
    TendstoUniformlyOn (fun i x => (F i x)⁻¹) (fun x => (f x)⁻¹) L (Ici 0) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hp := h.base
  have he := Metric.tendstoUniformlyOn_iff.mp h.calibration.uniform (ε * f 0 / 4) (by positivity)
  have hh := h.pointwise 0 le_rfl
  have hu := (hh.const_sub (f 0)).abs.div_const (f 0)
  rw [sub_self, abs_zero, zero_div] at hu
  filter_upwards [he, hu.eventually (gt_mem_nhds (show 0 < ε * f 0 / 4 by positivity)),
    hh.eventually (lt_mem_nhds (half_lt_self hp))] with i hi hi' hli x hx
  have ht := h.strict.monotoneOn self_mem_Ici hx hx
  have h₁ : |normalize f x - normalize (F i) x| < ε * f 0 / 4 := by
    simpa only [Real.dist_eq] using hi x hx
  have h₂ : |(f 0 - F i 0) / f x| < ε * f 0 / 4 := by
    rw [abs_div, abs_of_pos (h.pos hx)]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hp ht).trans_lt hi'
  have h₃ := (abs_add_le _ _).trans_lt (add_lt_add h₁ h₂)
  have h₄ : normalize f x - normalize (F i) x + (f 0 - F i 0) / f x =
      ((F i x)⁻¹ - (f x)⁻¹) * F i 0 := by
    simp only [normalize, div_eq_mul_inv]
    ring
  rw [h₄, abs_mul, abs_of_pos (h.positive i)] at h₃
  rw [dist_comm, Real.dist_eq, ← mul_lt_mul_iff_left₀ (h.positive i)]
  have hb := mul_lt_mul_of_pos_left (show f 0 / 2 < F i 0 from hli) hε
  exact h₃.trans (by linarith only [hb])

end ScaleCurve
end Rati.Learning
