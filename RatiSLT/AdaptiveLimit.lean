/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveScale
import Rati.Learning.CalibrationCurve

/-! # Calibration for a cap on the scaled null odds

The bounds on the finite-sample loss and the floor at one give
control even when selected records become arbitrarily rare.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
open Selection

private def clip (v : ℝ) := max 0 (min 1 (2 - v))

private theorem clip_eq {v : ℝ} (hv : v ∈ Ioc (1 : ℝ) 2) : clip v = 2 - v := by
  have hl := hv.1
  rw [clip, min_eq_right (by linarith only [hl]), max_eq_right (sub_nonneg.mpr hv.2)]

private theorem clipped_curve (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    CalibrationCurve atTop (fun n a => clip (minimumRisk P D Y n a))
      (fun a => 2 - adaptiveScale a) := by
  have hstrict : StrictMonoOn (fun a => 2 - adaptiveScale a) (Ici 0) :=
    fun _ ha _ hb hab => sub_lt_sub_left (adaptiveScale_strict ha hb hab) 2
  refine ⟨?_, ?_, ?_, hstrict, ?_, ?_⟩
  · intro n a ha b hb hab
    exact max_le_max le_rfl (min_le_min le_rfl
      (sub_le_sub_left ((sampleModel (hx n)).antitone ha hb hab) _))
  · intro n a _
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · intro a ha
    have hc : Continuous clip := by unfold clip; fun_prop
    have hv := (hc.tendsto _).comp (minimumRisk_limit hx hd ht ha)
    rw [clip_eq (adaptiveScale_mem ha)] at hv
    exact hv
  · intro a ha
    obtain ⟨hl, hu⟩ := adaptiveScale_mem ha
    exact ⟨sub_nonneg.mpr hu, by linarith only [hl]⟩
  intro y hy
  obtain ⟨b, hb, hby⟩ := ((eventually_ge_atTop (0 : ℝ)).and (adaptiveScale_top.eventually
    (gt_mem_nhds (show 1 < 2 - y by linarith only [hy.2])))).exists
  have ht : adaptiveScale b < 2 - y := hby
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc' hb
    (adaptiveScale_continuous.mono Icc_subset_Ici_self)
    (show 2 - y ∈ Icc (adaptiveScale b) (adaptiveScale 0) from
      ⟨ht.le, (sub_le_self _ hy.1.le).trans_eq adaptiveScale_zero.symm⟩)
  exact ⟨a, ha.1, by rw [he]; ring⟩

private theorem clip_error (hx : IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ i, |D n i| ≤ 1) (hr : 0 ≤ r) :
    |clip (minimumRisk P D Y n r) - (2 - minimumRisk P D Y n r)| ≤
      (meanConstant + 4 * errorCoeff) / time (D n) := by
  obtain ⟨hl, hu⟩ := minimumRisk_bounds hx hd hr
  have h₁ := div_pos meanConstant_pos (time_pos (D n))
  have h₂ := div_pos (mul_pos (show (0 : ℝ) < 4 by norm_num) errorCoeff_pos) (time_pos (D n))
  rw [clip, add_div, abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    rcases le_total 1 (2 - minimumRisk P D Y n r) with h | h
    · rw [min_eq_left h]
      exact le_trans (by linarith only [h₁, hl]) (le_max_right _ _)
    rw [min_eq_right h]
    exact le_trans (by linarith only [h₁, h₂]) (le_max_right _ _)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [hu, h₂])
    ((min_le_right _ _).trans (le_add_of_nonneg_left (add_nonneg h₁.le h₂.le)))

theorem minimumRisk_uniform (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoUniformlyOn (minimumRisk P D Y) adaptiveScale atTop (Ici 0) := by
  have h := Metric.tendstoUniformlyOn_iff.mp (clipped_curve hx hd ht).uniform
  have hh := (tendsto_const_nhds (x := meanConstant + 4 * errorCoeff)).div_atTop
    (time_top (n := id) ht)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [h _ (half_pos hε), hh.eventually (gt_mem_nhds (half_pos hε))]
    with n hn hi a ha
  have he := (clip_error (hx n) (hd n) ha).trans_lt hi
  have h₁ := hn a ha
  rw [Real.dist_eq] at h₁ ⊢
  have hv := (abs_sub_le _ _ _).trans_lt ((add_lt_add h₁ he).trans_eq (add_halves ε))
  rwa [sub_sub_sub_cancel_left, abs_sub_comm] at hv


theorem minimumRisk_along (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {A : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 ≤ A n)
    (he : Tendsto (fun n => adaptiveScale (A n)) atTop (𝓝 r)) :
    Tendsto (fun n => minimumRisk P D Y n (A n)) atTop (𝓝 r) := by
  refine he.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
  filter_upwards [ha, Metric.tendstoUniformlyOn_iff.mp (minimumRisk_uniform hx hd ht) ε hε]
    with n hn hi
  simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hi (A n) hn

end Rati.SLT.DiscountProbe.Local
