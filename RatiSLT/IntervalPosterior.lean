/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Uniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A uniform posterior comparison on an interval

A lower likelihood floor on a short neighborhood of the fitted point
and an integrable upper envelope suffice. This includes fits on the
boundary. The target for squared error is arbitrary.
-/

noncomputable section
namespace Rati.SLT.IntervalPosterior

open MeasureTheory Set

private abbrev U := Icc (-1 : ℝ) 1

variable {w r p a b c : ℝ} {F : ℝ → ℝ}

private theorem interval_mass (hab : a ≤ b) (u : ℝ) :
    (∫ x in Icc a b, (x - u) ^ 2) = ((b - u) ^ 3 - (a - u) ^ 3) / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun x : ℝ => x ^ 2), integral_pow]
  norm_num

private theorem local_variance (v : ℝ) (hr : 0 ≤ r) :
    r * ((|v| + r) ^ 2 / 32) ≤ ((v + r) ^ 3 - v ^ 3) / 3 := by
  have h : (|v| + r) ^ 2 / 32 ≤ v ^ 2 + v * r + r ^ 2 / 3 := by
    have hu : (|v| + r) ^ 2 ≤ 2 * (v ^ 2 + r ^ 2) := by
      nlinarith only [sq_nonneg (|v| - r), sq_abs v]
    nlinarith only [hu, sq_nonneg (15 * v + 8 * r), sq_nonneg r]
  exact (mul_le_mul_of_nonneg_left h hr).trans_eq (by ring)

private theorem inward (hw : |w| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) (u : ℝ) :
    ∃ a b, a ≤ b ∧ Icc a b ⊆ U ∧ b - a = r ∧ (∀ x ∈ Icc a b, |x - w| ≤ r) ∧
      r * ((|w - u| + r) ^ 2 / 32) ≤ ∫ x in Icc a b, (x - u) ^ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hw
  rcases le_total w 0 with h | h
  · have h' : w ≤ w + r := by linarith
    refine ⟨w, w + r, h', Icc_subset_Icc hl (by linarith), by ring, ?_, ?_⟩
    · exact fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [interval_mass h', show w + r - u = w - u + r by ring]
    exact local_variance _ hr.le
  · have h' : w - r ≤ w := by linarith
    refine ⟨w - r, w, h', Icc_subset_Icc (by linarith) hu, by ring, ?_, ?_⟩
    · exact fun x hx => abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [interval_mass h', abs_sub_comm w u]
    exact (local_variance (u - w) hr.le).trans_eq (by ring)

theorem lower (hw : |w| ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) (hc : 0 < c)
    (hF : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hl : ∀ x ∈ U, |x - w| ≤ r → c ≤ F x) (u : ℝ) :
    c * r ≤ (∫ x in U, F x) ∧
    c * (r * ((|w - u| + r) ^ 2 / 32)) ≤ (∫ x in U, (x - u) ^ 2 * F x) := by
  obtain ⟨a, b, hab, hsub, heq, he, hi⟩ := inward hw hr hr' u
  have h₁ : Continuous (fun x : ℝ => (x - u) ^ 2) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => (x - u) ^ 2 * F x) := h₁.mul hF
  have hst : Icc a b ≤ᵐ[volume] U := Filter.Eventually.of_forall fun _ => @hsub _
  constructor
  · have hconst : Continuous (fun _ : ℝ => c) := continuous_const
    have h := setIntegral_mono_on (hconst.integrableOn_Icc (a := a) (b := b))
      hF.integrableOn_Icc measurableSet_Icc (fun x hx => hl x (hsub hx) (he x hx))
      (μ := volume)
    rw [setIntegral_const, Real.volume_real_Icc, heq, max_eq_left hr.le, smul_eq_mul,
      mul_comm] at h
    exact h.trans (setIntegral_mono_set hF.integrableOn_Icc
      (Filter.Eventually.of_forall hn) hst)
  · refine (mul_le_mul_of_nonneg_left hi hc.le).trans ?_
    rw [← integral_const_mul]
    refine (setIntegral_mono_on (h₁.integrableOn_Icc.const_mul c)
      h₂.integrableOn_Icc measurableSet_Icc fun x hx => ?_).trans
      (setIntegral_mono_set h₂.integrableOn_Icc
        (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hn x)) hst)
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hl x (hsub hx) (he x hx)) (sq_nonneg _)

private def profile (p w x : ℝ) := 1 / (1 + (p * (x - w)) ^ 2)

private theorem continuous_profile (p w : ℝ) : Continuous (profile p w) :=
  Continuous.div (g := fun x => 1 + (p * (x - w)) ^ 2)
    continuous_const (by fun_prop) (fun x => by positivity)

private theorem profile_mass (hp : 0 < p) (w : ℝ) :
    (∫ x in U, profile p w x) ≤ Real.pi * p⁻¹ := by
  let G x := Real.arctan (p * (x - w)) / p
  have hd (x : ℝ) : HasDerivAt G (profile p w x) x := by
    have h := ((Real.hasDerivAt_arctan (p * (x - w))).comp x
      (((hasDerivAt_id' x).sub_const w).const_mul p)).div_const p
    convert h using 1
    · rfl
    unfold profile
    field_simp
  have he : (∫ x in U, profile p w x) = G 1 - G (-1) := by
    rw [show U = Icc (-1 : ℝ) 1 by rfl, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((continuous_profile p w).intervalIntegrable _ _)
  rw [he]
  unfold G
  rw [← sub_div, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by
    linarith only [Real.arctan_lt_pi_div_two (p * (1 - w)),
      Real.neg_pi_div_two_lt_arctan (p * (-1 - w))]) hp.le

private theorem envelope {C : ℝ} (hp : 0 < p) (x : ℝ) (hn : 0 ≤ F x)
    (h : (1 + p * |x - w|) ^ 4 * F x ≤ C) :
    (1 + p * |x - w|) ^ 2 * F x ≤ C * profile p w x := by
  have he : 1 + (p * (x - w)) ^ 2 ≤ (1 + p * |x - w|) ^ 2 := by
    rw [← sq_abs (p * _), abs_mul, abs_of_pos hp]
    nlinarith only [mul_nonneg hp.le (abs_nonneg (x - w))]
  rw [profile, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_trans (le_of_eq ?_) h)
  ring

private theorem distance (hp : 0 < p) (x w u : ℝ) :
    |x - u| ≤ (|w - u| + p⁻¹) * (1 + p * |x - w|) := by
  refine (abs_sub_le x w u).trans ?_
  rw [mul_add, mul_one, add_mul, ← mul_assoc p⁻¹, inv_mul_cancel₀ hp.ne', one_mul]
  linarith only [inv_pos.mpr hp, mul_nonneg (abs_nonneg (w - u))
    (mul_nonneg hp.le (abs_nonneg (x - w)))]

theorem upper {C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (hF : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hu : ∀ x ∈ U, (1 + p * |x - w|) ^ 4 * F x ≤ C) (u : ℝ) :
    (∫ x in U, F x) ≤ C * (Real.pi * p⁻¹) ∧
    (∫ x in U, (x - u) ^ 2 * F x) ≤ (|w - u| + p⁻¹) ^ 2 * (C * (Real.pi * p⁻¹)) := by
  have he := mul_le_mul_of_nonneg_left (profile_mass hp w) hC.le
  rw [← integral_const_mul] at he
  have hi := (continuous_profile p w).integrableOn_Icc (μ := volume)
    (a := -1) (b := 1) |>.const_mul C
  have hs x hx := envelope hp x (hn x) (hu x hx)
  constructor
  · refine (setIntegral_mono_on hF.integrableOn_Icc hi measurableSet_Icc
      fun x hx => ?_).trans he
    exact (le_mul_of_one_le_left (hn x) (one_le_pow₀
      (show 1 ≤ 1 + p * |x - w| from le_add_of_nonneg_right (by positivity)))).trans (hs x hx)
  · have h₁ : Continuous (fun x : ℝ => (x - u) ^ 2 * F x) := by fun_prop
    have h := mul_le_mul_of_nonneg_left he (sq_nonneg (|w - u| + p⁻¹))
    rw [← integral_const_mul] at h
    refine (setIntegral_mono_on h₁.integrableOn_Icc (hi.const_mul _) measurableSet_Icc
      fun x hx => ?_).trans h
    have hd := pow_le_pow_left₀ (abs_nonneg _) (distance hp x w u) 2
    rw [sq_abs, mul_pow] at hd
    exact (mul_le_mul_of_nonneg_right hd (hn x)).trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (hs x hx) (sq_nonneg _)))

theorem posterior_bounds {C : ℝ} (hw : |w| ≤ 1) (hp : 1 ≤ p) (hc : 0 < c) (hC : 0 < C)
    (hF : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hl : ∀ x ∈ U, |x - w| ≤ p⁻¹ → c ≤ F x)
    (hu : ∀ x ∈ U, (1 + p * |x - w|) ^ 4 * F x ≤ C) (u : ℝ) :
    let X := posteriorMean volume U (fun x => (x - u) ^ 2) F
    let s := |w - u| + p⁻¹
    c / (32 * C * Real.pi) * s ^ 2 ≤ X ∧ X ≤ C * Real.pi / c * s ^ 2 := by
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨ha, hb⟩ := lower hw (inv_pos.mpr hp') (inv_le_one_of_one_le₀ hp) hc hF hn hl u
  obtain ⟨hd, he⟩ := upper hp' hC hF hn hu u
  have hz := (mul_pos hc (inv_pos.mpr hp')).trans_le ha
  dsimp only [posteriorMean]
  constructor
  · rw [le_div_iff₀ hz]
    refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans (le_trans (le_of_eq ?_) hb)
    field_simp
  · rw [div_le_iff₀ hz]
    refine he.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha (by positivity)))
    field_simp

end Rati.SLT.IntervalPosterior
