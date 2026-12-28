/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductProbe
import RatiSLT.ProductAtom

/-! # An upper bound on the latent Bayes factor including the null

A short interval around zero is controlled either by the prior atom, or
by direct evidence on a neighboring interval in the direction of the score.
The bound holds on every record, however large the score.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set ScaleIdentity DiscountProbe

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {δ r : ℝ}

private theorem adjacent_interval (s : ℝ) (hd : 0 < δ) :
    ∃ a b : ℝ, b - a = δ ∧ ∀ x ∈ Icc a b, |x| ≤ 3 * δ ∧ 2 * (|s| * δ) ≤ s * x := by
  rcases le_total 0 s with hs | hs
  · refine ⟨2 * δ, 3 * δ, by ring, fun x hx => ?_⟩
    rw [abs_of_nonneg hs]
    exact ⟨abs_le.mpr ⟨by linarith [hx.1], hx.2⟩,
      by linarith only [mul_le_mul_of_nonneg_left hx.1 hs]⟩
  refine ⟨-(3 * δ), -(2 * δ), by ring, fun x hx => ?_⟩
  rw [abs_of_nonpos hs]
  exact ⟨abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩,
    by linarith only [mul_le_mul_of_nonpos_left hx.2 hs]⟩

private theorem probe_eq (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :
    likelihood d a x = likelihood d a 0 * Real.exp (score d 0 a * x - divergence d 0 x) := by
  have he := likelihood_ratio d a 0 x
  rw [sub_zero] at he
  exact ((div_eq_iff (likelihood_pos _ _ _).ne').mp he).trans (mul_comm _ _)

private theorem peak_inside (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (hδ : 3 * δ ≤ 1)
    {x : ℝ} (hx : |x| ≤ δ) :
    likelihood d a x ≤ likelihood d a 0 * Real.exp (|score d 0 a| * δ) := by
  have h := divergence_bounds hd (by simp : |(0 : ℝ)| ≤ 1) (hx.trans (by linarith))
  have hk := curvature_pos
  have hB := strength_nonneg d
  have h₀ : 0 ≤ divergence d 0 x := le_trans (by positivity) h.1
  rw [probe_eq d a x]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    ((sub_le_self _ h₀).trans ?_)) (likelihood_pos _ _ _).le
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))

private theorem peak_outside (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool)
    (hp : 0 < δ) (hδ : 3 * δ ≤ 1) (hs : strength d * (3 * δ) ^ 2 / 2 ≤ |score d 0 a| * δ) :
    δ * (likelihood d a 0 * Real.exp (|score d 0 a| * δ)) ≤ 2 * direct (likelihood d a) 1 := by
  obtain ⟨b, c, hbc, he⟩ := adjacent_interval (score d 0 a) hp
  have hh : Icc b c ⊆ unitInterval := fun x hx => abs_le.mp ((he x hx).1.trans hδ)
  have hi : IntegrableOn (likelihood d a) unitInterval volume :=
    (continuous_likelihood d a).integrableOn_Icc
  let M := likelihood d a 0 * Real.exp (|score d 0 a| * δ)
  have hM : (∫ _ in Icc b c, M) = δ * M := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, hbc, max_eq_left hp.le]
  simp only [direct, Pi.one_apply, one_mul,
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [← hM]
  refine (setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_ne_top)
    (hi.mono_set hh) measurableSet_Icc ?_).trans (setIntegral_mono_set hi
      (ae_of_all _ fun _ => (likelihood_pos _ _ _).le) (ae_of_all _ fun _ => @hh _))
  intro x hx
  obtain ⟨h₁, h₂⟩ := he x hx
  have hv := (divergence_bounds hd (by simp : |(0 : ℝ)| ≤ 1) (h₁.trans hδ)).2
  have h₃ := pow_le_pow_left₀ (abs_nonneg x) h₁ 2
  rw [sub_zero] at hv
  rw [sq_abs] at h₃
  rw [probe_eq d a x]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith only [hv, h₂, hs, mul_le_mul_of_nonneg_left h₃ (strength_nonneg d)]))
    (likelihood_pos _ _ _).le

private theorem peak_bound (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (hr : 0 ≤ r)
    (hp : 0 < δ) (hδ : 3 * δ ≤ 1)
    (hb : δ * Real.exp (strength d * (3 * δ) ^ 2 / 2) ≤ r) :
    δ * (likelihood d a 0 * Real.exp (|score d 0 a| * δ)) ≤
      2 * (r * likelihood d a 0 + direct (likelihood d a) 1) := by
  have h₀ := likelihood_pos d a 0
  have h₁ := direct_pos (continuous_likelihood d a) (likelihood_pos _ _)
  rcases le_total (strength d * (3 * δ) ^ 2 / 2) (|score d 0 a| * δ) with h | h
  · exact (peak_outside hd a hp hδ h).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_nonneg hr h₀.le)) zero_le_two)
  have h' := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) hp.le).trans hb
  rw [mul_left_comm]
  linarith only [mul_le_mul_of_nonneg_left h' h₀.le, mul_nonneg hr h₀.le, h₁]

theorem slab_factor_bound (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (hr : 0 ≤ r)
    (hp : 0 < δ) (hδ : 3 * δ ≤ 1)
    (hb : δ * Real.exp (strength d * (3 * δ) ^ 2 / 2) ≤ r) :
    slab r (likelihood d a) * factor (likelihood d a) ≤ 2 - Real.log δ := by
  have hc := continuous_likelihood d a
  have h₀ := likelihood_pos d a 0
  have h₁ := direct_pos hc (likelihood_pos _ _)
  have hδ' : δ ≤ 1 := by linarith
  let M := likelihood d a 0 * Real.exp (|score d 0 a| * δ)
  have hh (t : ℝ) (ht : t ∈ Icc 0 δ) : slice (likelihood d a) t ≤ 2 * M := by
    have he : (∫ _ in unitInterval, M) = 2 * M := by
      rw [setIntegral_const, smul_eq_mul, unitInterval, Real.volume_real_Icc]
      norm_num
    rw [← he, slice]
    refine setIntegral_mono_on (Continuous.integrableOn_Icc (hc.comp (by fun_prop)))
      (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc fun x hx => ?_
    refine peak_inside hd a hδ ?_
    rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_right ht.1 (abs_le.mpr hx)).trans ht.2
  have hn := intervalIntegral.integral_mono_on (μ := volume) hp.le
    ((continuous_slice hc).intervalIntegrable _ _) intervalIntegrable_const hh
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hn
  have hm : δ * M ≤ _ := peak_bound hd a hr hp hδ hb
  have ht := evidence_split_upper hc (fun x => (likelihood_pos _ _ _).le) hp hδ'
  rw [slab, factor, div_mul_div_comm, mul_comm (direct _ 1) (latent _ 1),
    mul_div_mul_right _ _ h₁.ne',
    div_le_iff₀ (by positivity)]
  linarith only [hn, hm, ht, mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hp.le hδ') (mul_nonneg hr h₀.le)]

end Rati.SLT.ProductModel
