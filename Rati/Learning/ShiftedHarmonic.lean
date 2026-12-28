/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The shifted harmonic mean

Averaging the fraction x/(x+V) amounts to replacing V by its
harmonic mean after shifting by x and then shifting back. As x
increases from zero to infinity this interpolates strictly between
the harmonic and arithmetic means for nonconstant positive losses.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Ω → ℝ} {x y : ℝ}

def reciprocalMean (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) :=
  ∫ ω, (V ω + x)⁻¹ ∂P

def shiftedHarmonic (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) :=
  (reciprocalMean P V x)⁻¹ - x

structure PositiveReport (P : Measure Ω) (V : Ω → ℝ) : Prop where
  measurable : Measurable V
  integrable : Integrable V P
  floor : ∃ b > (0 : ℝ), ∀ ω, b ≤ V ω

namespace PositiveReport

variable (h : PositiveReport P V)
include h

omit [IsProbabilityMeasure P] in
theorem pos (ω : Ω) : 0 < V ω := by
  obtain ⟨_, hb, hv⟩ := h.floor
  exact hb.trans_le (hv ω)

theorem integrable_inv (hx : 0 ≤ x) : Integrable (fun ω => (V ω + x)⁻¹) P := by
  obtain ⟨b, hb, hv⟩ := h.floor
  refine (integrable_const b⁻¹).mono'
    ((h.measurable.add measurable_const).inv.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (h.pos ω).le hx))]
  exact inv_anti₀ hb ((hv ω).trans (le_add_of_nonneg_right hx))

theorem reciprocal_pos (hx : 0 ≤ x) : 0 < reciprocalMean P V x := by
  have hp (ω) := inv_pos.mpr (add_pos_of_pos_of_nonneg (h.pos ω) hx)
  rw [reciprocalMean, integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le)
    (h.integrable_inv hx),
    show Function.support (fun ω => (V ω + x)⁻¹) = univ from
      eq_univ_of_forall fun ω => (hp ω).ne', measure_univ]
  exact zero_lt_one

theorem shifted_lower (hx : 0 ≤ x) {b : ℝ} (hb : 0 < b) (hv : ∀ ω, b ≤ V ω) :
    b ≤ shiftedHarmonic P V x := by
  have hi := integral_mono (h.integrable_inv hx) (integrable_const (b + x)⁻¹)
    (fun ω => inv_anti₀ (add_pos_of_pos_of_nonneg hb hx) (add_le_add_left (hv ω) x))
  rw [integral_const, probReal_univ, one_smul] at hi
  rw [shiftedHarmonic, le_sub_iff_add_le]
  exact (inv_inv _).symm.trans_le (inv_anti₀ (h.reciprocal_pos hx) hi)

theorem shifted_pos (hx : 0 ≤ x) : 0 < shiftedHarmonic P V x := by
  obtain ⟨_, hb, hv⟩ := h.floor
  exact hb.trans_le (h.shifted_lower hx hb hv)

omit [IsProbabilityMeasure P] h in
theorem fraction_mean (P : Measure Ω) (V : Ω → ℝ) (x : ℝ) :
    (∫ ω, x / (V ω + x) ∂P) = x / (shiftedHarmonic P V x + x) := by
  simp only [shiftedHarmonic, sub_add_cancel, div_eq_mul_inv, inv_inv, reciprocalMean,
    integral_const_mul]

theorem continuous : ContinuousOn (shiftedHarmonic P V) (Ici 0) := by
  obtain ⟨b, hb, hv⟩ := h.floor
  have hr : ContinuousOn (reciprocalMean P V) (Ici 0) := by
    refine continuousOn_of_dominated (F := fun x ω => (V ω + x)⁻¹)
      (fun _ hx => (h.integrable_inv hx).aestronglyMeasurable)
      (fun x hx => ae_of_all _ fun ω => ?_) (integrable_const b⁻¹) (ae_of_all _ fun ω => ?_)
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (h.pos ω).le hx))]
      exact inv_anti₀ hb ((hv ω).trans (le_add_of_nonneg_right hx))
    exact (continuousOn_const.add continuousOn_id).inv₀
      (fun _ hx => (add_pos_of_pos_of_nonneg (h.pos ω) hx).ne')
  exact (hr.inv₀ (fun _ hx => (h.reciprocal_pos hx).ne')).sub continuousOn_id

private def tangent (d m z : ℝ) := m / (1 + d * m) + (z - m) / (1 + d * m) ^ 2

omit h [IsProbabilityMeasure P] in
private theorem tangent_gap {d m z : ℝ} (hd : 0 < d) (hm : 0 < m) (hz : 0 < z) :
    tangent d m z - z / (1 + d * z) =
      d * (z - m) ^ 2 / ((1 + d * z) * (1 + d * m) ^ 2) := by
  unfold tangent
  field_simp
  ring

/-- Equality at two shifts would force an almost surely constant report. -/
theorem strict (hn : ∀ r, ¬ V =ᵐ[P] fun _ => r) :
    StrictMonoOn (shiftedHarmonic P V) (Ici 0) := by
  intro x hx y hy hxy
  let Z := fun ω => (V ω + x)⁻¹
  let d := y - x
  let m := reciprocalMean P V x
  have hd : 0 < d := sub_pos.mpr hxy
  have hm : 0 < m := h.reciprocal_pos hx
  have hp (ω) : 0 < Z ω := inv_pos.mpr (add_pos_of_pos_of_nonneg (h.pos ω) hx)
  have hu (ω) : tangent d m (Z ω) - (V ω + y)⁻¹ =
      d * (Z ω - m) ^ 2 / ((1 + d * Z ω) * (1 + d * m) ^ 2) := by
    have he : (V ω + y)⁻¹ = Z ω / (1 + d * Z ω) := by
      have hv := add_pos_of_pos_of_nonneg (h.pos ω) hx
      have hw := add_pos_of_pos_of_nonneg (h.pos ω) hy
      rw [eq_div_iff (by have := hp ω; positivity)]
      unfold Z d
      field_simp
      ring
    rw [he]
    exact tangent_gap hd hm (hp ω)
  have hz : Integrable Z P := h.integrable_inv hx
  have hs : Integrable (fun ω => (Z ω - m) / (1 + d * m) ^ 2) P :=
    (hz.sub (integrable_const m)).div_const _
  have hi : Integrable (fun ω => tangent d m (Z ω)) P := (integrable_const _).add hs
  have hmean : (∫ ω, tangent d m (Z ω) ∂P) = m / (1 + d * m) := by
    unfold tangent
    rw [integral_add (integrable_const _) hs, integral_const, integral_div,
      integral_sub hz (integrable_const _), integral_const, probReal_univ, one_smul, one_smul,
      show (∫ ω, Z ω ∂P) = m
        from rfl, sub_self, zero_div, add_zero]
  have hle : (fun ω => (V ω + y)⁻¹) ≤ᵐ[P] fun ω => tangent d m (Z ω) := by
    refine ae_of_all _ fun ω => sub_nonneg.mp ?_
    rw [hu]
    have := hp ω
    positivity
  have ht : reciprocalMean P V y < m / (1 + d * m) := by
    rw [← hmean, reciprocalMean]
    refine lt_of_le_of_ne (integral_mono_ae (h.integrable_inv hy) hi hle) fun he => ?_
    apply hn (m⁻¹ - x)
    filter_upwards [(integral_eq_iff_of_ae_le (h.integrable_inv hy) hi hle).mp he] with ω hω
    have he' := hu ω
    rw [← hω, sub_self] at he'
    have hZ : Z ω = m := by
      by_contra hh
      have := hp ω
      exact (div_pos (mul_pos hd (sq_pos_of_ne_zero (sub_ne_zero.mpr hh))) (by positivity)).ne he'
    rw [← hZ, show Z ω = (V ω + x)⁻¹ from rfl, inv_inv, add_sub_cancel_right]
  have hh := one_div_lt_one_div_of_lt (h.reciprocal_pos hy) ht
  rw [one_div, one_div, inv_div, add_div, one_div, mul_div_cancel_right₀ _ hm.ne'] at hh
  change m⁻¹ - x < (reciprocalMean P V y)⁻¹ - y
  unfold d at hh
  linarith only [hh]

omit [IsProbabilityMeasure P] in
private theorem weighted_limit {U : Ω → ℝ} (hu : Integrable U P) :
    Tendsto (fun x => ∫ ω, U ω * (x / (V ω + x)) ∂P) atTop (𝓝 (∫ ω, U ω ∂P)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => ‖U ω‖)
    (Eventually.of_forall fun _ => hu.aestronglyMeasurable.mul
      ((measurable_const.div (h.measurable.add measurable_const)).aestronglyMeasurable))
    ?_ hu.norm (ae_of_all _ fun ω => ?_)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    refine ae_of_all _ fun ω => ?_
    have hp := add_pos_of_pos_of_nonneg (h.pos ω) hx
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg hx hp.le)]
    exact mul_le_of_le_one_right (norm_nonneg _)
      ((div_le_one hp).mpr (le_add_of_nonneg_left (h.pos ω).le))
  have hl := ((tendsto_const_nhds (x := V ω)).div_atTop
    (tendsto_atTop_add_const_left _ (V ω) tendsto_id)).const_sub 1
  have ht := hl.const_mul (U ω)
  rw [sub_zero, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [id_eq, one_sub_div (add_pos_of_pos_of_nonneg (h.pos ω) hx).ne',
    add_sub_cancel_left]

theorem limit : Tendsto (shiftedHarmonic P V) atTop (𝓝 (∫ ω, V ω ∂P)) := by
  have ht := h.weighted_limit (integrable_const (1 : ℝ))
  simp only [one_mul, integral_const, probReal_univ, one_smul] at ht
  have hl := (h.weighted_limit h.integrable).div ht one_ne_zero
  rw [div_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hp := h.reciprocal_pos hx.le
  have hi : Integrable (fun ω => x * (V ω + x)⁻¹) P := (h.integrable_inv hx.le).const_mul _
  have he (ω) : V ω * (x / (V ω + x)) = x - x * (x * (V ω + x)⁻¹) := by
    have hv := h.pos ω
    field_simp
    ring
  simp only [Pi.div_apply, he, integral_sub (integrable_const _) (hi.const_mul x),
    integral_const, probReal_univ, one_smul]
  simp only [div_eq_mul_inv, integral_const_mul]
  change (x - x * (x * reciprocalMean P V x)) * (x * reciprocalMean P V x)⁻¹ =
    (reciprocalMean P V x)⁻¹ - x
  field_simp

theorem lt_mean (hn : ∀ r, ¬ V =ᵐ[P] fun _ => r) (hx : 0 ≤ x) :
    shiftedHarmonic P V x < ∫ ω, V ω ∂P := by
  have h' := h.strict hn
  have hy : 0 ≤ x + 1 := by positivity
  refine (h' hx hy (lt_add_one _)).trans_le (ge_of_tendsto h.limit ?_)
  filter_upwards [eventually_ge_atTop (x + 1)] with y hxy
  exact h'.monotoneOn hy (hy.trans hxy) hxy

/-- The shifted harmonic mean leaves a set of positive mass strictly below it. -/
theorem below (hn : ∀ r, ¬ V =ᵐ[P] fun _ => r) (hx : 0 ≤ x) :
    ¬ ∀ᵐ ω ∂P, shiftedHarmonic P V x ≤ V ω := by
  intro hle
  have hi : (fun ω => (V ω + x)⁻¹) ≤ᵐ[P] fun _ => reciprocalMean P V x := by
    filter_upwards [hle] with ω hω
    have hi := inv_anti₀ (add_pos_of_pos_of_nonneg (h.shifted_pos hx) hx)
      (add_le_add_left hω x)
    simpa only [shiftedHarmonic, sub_add_cancel, inv_inv] using hi
  have he : (∫ ω, (V ω + x)⁻¹ ∂P) = ∫ _ : Ω, reciprocalMean P V x ∂P := by
    rw [integral_const, probReal_univ, one_smul]
    rfl
  apply hn (shiftedHarmonic P V x)
  filter_upwards [(integral_eq_iff_of_ae_le (h.integrable_inv hx) (integrable_const _) hi).mp he]
    with ω hω
  unfold shiftedHarmonic
  rw [← hω, inv_inv, add_sub_cancel_right]

theorem strict_lower (hn : ∀ r, ¬ V =ᵐ[P] fun _ => r) (hx : 0 ≤ x)
    {b : ℝ} (hv : ∀ ω, b ≤ V ω) : b < shiftedHarmonic P V x := by
  exact lt_of_not_ge fun he => h.below hn hx (ae_of_all _ fun ω => he.trans (hv ω))

end PositiveReport
end Rati.Learning
