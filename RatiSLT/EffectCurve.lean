/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordEffect

/-! # The mean fraction of risk attributable to the model change

Averaging the critical fraction over a standard normal gives a
strictly increasing curve from zero to one. Replacing the squared
score by its mean gives a strict lower bound on this curve.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {q : ℝ}

def gaussianEffect (q : ℝ) := ∫ z, fraction q z ∂gaussianReal 0 1

theorem fraction_strict (z : ℝ) : StrictMonoOn (fun q => fraction q z) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  change fraction x z < fraction y z
  unfold fraction ModelEffect.fraction
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hxy (show 0 < 2 * (1 + z ^ 2) by positivity)]

theorem continuous_fraction (hq : 0 ≤ q) : Continuous (fraction q) :=
  (continuous_const (y := q)).div
    (show Continuous (fun z : ℝ => 2 * (1 + z ^ 2) + q) by fun_prop)
    fun _ => ne_of_gt (by positivity)

theorem gaussianEffect_zero : gaussianEffect 0 = 0 := by
  simp [gaussianEffect, fraction, ModelEffect.fraction]

theorem gaussianEffect_continuous : ContinuousOn gaussianEffect (Ici 0) := by
  refine continuousOn_of_dominated (F := fraction) (fun _ hq =>
    (continuous_fraction hq).aestronglyMeasurable)
    (fun q hq => ae_of_all _ fun z => ?_) (integrable_const (1 : ℝ)) (ae_of_all _ fun z => ?_)
  · obtain ⟨hl, hu⟩ := fraction_mem hq z
    rw [Real.norm_eq_abs, abs_of_nonneg hl]
    exact hu
  refine continuousOn_id.div
    (show ContinuousOn (fun q : ℝ => 2 * (1 + z ^ 2) + q) (Ici 0) by fun_prop) fun q hq => ?_
  change 0 ≤ q at hq
  exact ne_of_gt (show 0 < 2 * (1 + z ^ 2) + q by positivity)

private theorem average_lt {f g : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) (hg : Integrable g (gaussianReal 0 1))
    (hlt : ∀ᵐ z ∂gaussianReal 0 1, f z < g z) :
    (∫ z, f z ∂gaussianReal 0 1) < ∫ z, g z ∂gaussianReal 0 1 := by
  have hle : f ≤ᵐ[gaussianReal 0 1] g := hlt.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_mono_ae hf hg hle) fun he => ?_
  obtain ⟨_, hl, he⟩ := (hlt.and ((integral_eq_iff_of_ae_le hf hg hle).mp he)).exists
  exact hl.ne he

theorem fraction_integrable (hq : 0 ≤ q) : Integrable (fraction q) (gaussianReal 0 1) :=
  integrable_fraction measurable_const (fun _ => hq) measurable_id

theorem gaussianEffect_strict : StrictMonoOn gaussianEffect (Ici 0) :=
  fun _ hx _ hy hxy => average_lt (fraction_integrable hx) (fraction_integrable hy)
    (ae_of_all _ fun z => fraction_strict z hx hy hxy)

theorem gaussianEffect_range : MapsTo gaussianEffect (Ici 0) (Ico 0 1) := by
  intro q hq
  refine ⟨integral_nonneg (fun z => (fraction_mem hq z).1), ?_⟩
  change 0 ≤ q at hq
  have h : ∀ z : ℝ, fraction q z < 1 := fun z =>
    (div_lt_one (by positivity)).mpr (lt_add_of_pos_left _ (by positivity))
  have he := average_lt (fraction_integrable hq) (integrable_const 1) (ae_of_all _ h)
  rwa [integral_const, probReal_univ, one_smul] at he

theorem gaussianEffect_upper (hq : 0 < q) : gaussianEffect q < q / (2 + q) := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h : ∀ᵐ z ∂gaussianReal 0 1, fraction q z < q / (2 + q) := by
    filter_upwards [Measure.ae_ne _ 0] with z hz
    exact div_lt_div_of_pos_left hq (by positivity) (by linarith only [sq_pos_of_ne_zero hz])
  have he := average_lt (fraction_integrable hq.le) (integrable_const _) h
  rwa [integral_const, probReal_univ, one_smul] at he


theorem gaussianEffect_lower (hq : 0 < q) : q / (4 + q) < gaussianEffect q := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let k := 2 * q / (4 + q) ^ 2
  let f := fun z : ℝ => q / (4 + q) + k * (1 - z ^ 2)
  have h : ∀ᵐ z ∂gaussianReal 0 1, f z < fraction q z := by
    filter_upwards [Measure.ae_ne _ 1, Measure.ae_ne _ (-1)] with z hz hz'
    have he : z ^ 2 ≠ 1 := mt sq_eq_one_iff.mp (not_or.mpr ⟨hz, hz'⟩)
    have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
    unfold f k fraction ModelEffect.fraction
    field_simp
    linarith only [hp]
  have hi : Integrable (fun z => z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hj : Integrable (fun z => k * (1 - z ^ 2)) (gaussianReal 0 1) :=
    ((integrable_const (1 : ℝ)).sub hi).const_mul k
  have he := average_lt ((integrable_const _).add hj) (fraction_integrable hq.le) h
  change (∫ z, q / (4 + q) + k * (1 - z ^ 2) ∂gaussianReal 0 1) < gaussianEffect q at he
  rw [integral_add (integrable_const _) hj, integral_const_mul,
    integral_sub (integrable_const _) hi, normal_second] at he
  simpa using he

theorem gaussianEffect_onto (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
    ∃ q ≥ 0, gaussianEffect q = y := by
  let b := 4 * y / (1 - y)
  have hl := hy.1
  have hu := sub_pos.mpr hy.2
  have hb : 0 < b := by unfold b; positivity
  have he : y = b / (4 + b) := by
    rw [eq_div_iff (by positivity)]
    unfold b
    field_simp
    ring
  obtain ⟨q, hq, hq'⟩ := intermediate_value_Icc hb.le
    (gaussianEffect_continuous.mono Icc_subset_Ici_self)
    (show y ∈ Icc (gaussianEffect 0) (gaussianEffect b) from
      ⟨gaussianEffect_zero.trans_le hl.le, he.trans_le (gaussianEffect_lower hb).le⟩)
  exact ⟨q, hq.1, hq'⟩

end Rati.SLT.DiscountProbe.Local
