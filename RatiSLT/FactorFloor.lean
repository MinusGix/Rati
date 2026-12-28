/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedFactor

/-! # A global lower bound for the latent evidence ratio

The multiplier interval of width 1 / (1 + |score|) next to one
preserves at least an exp(-1) fraction of every direct likelihood.
The bound controls very unlikely records even for unbounded prior odds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {x y : ℝ}
open ScaleIdentity

private theorem likelihood_shrink (hx : x ∈ ProductModel.unitInterval)
    (hy : y ∈ Icc (1 - (1 + |score d 0 a|)⁻¹) 1) :
    Real.exp (-1) * likelihood d a x ≤ likelihood d a (x * y) := by
  have hh : |y| ≤ 1 :=
    abs_le.mpr ⟨le_trans (by
      linarith only [inv_le_one_of_one_le₀
        (show 1 ≤ 1 + |score d 0 a| from le_add_of_nonneg_right (abs_nonneg _))]) hy.1, hy.2⟩
  have hg : divergence d 0 (x * y) ≤ divergence d 0 x := by
    simp only [divergence, mul_zero, kl_choice]
    refine Finset.sum_le_sum fun i _ => Real.log_le_log (Real.cosh_pos _) ?_
    rw [Real.cosh_le_cosh, ← mul_assoc, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hh
  have hs : score d 0 a * x * (1 - y) ≤ 1 := by
    have hl : score d 0 a * x ≤ 1 + |score d 0 a| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hx)).trans
        (le_add_of_nonneg_left zero_le_one)
    refine (mul_le_mul hl (show 1 - y ≤ (1 + |score d 0 a|)⁻¹ by linarith only [hy.1])
      (sub_nonneg.mpr hy.2) (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
  rw [← div_le_div_iff_of_pos_right (likelihood_pos d a 0), mul_div_assoc,
    likelihood_ratio, likelihood_ratio, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hs, hg]

private theorem slice_floor (d : ι → ℝ) (a : ι → Bool)
    (hx : x ∈ ProductModel.unitInterval) :
    (1 + |score d 0 a|)⁻¹ * (Real.exp (-1) * likelihood d a x) ≤ slice (likelihood d a) x := by
  let δ := (1 + |score d 0 a|)⁻¹
  have hp : 0 < δ := by unfold δ; positivity
  have hh : δ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg _))
  have hs : Icc (1 - δ) 1 ⊆ ProductModel.unitInterval :=
    Icc_subset_Icc (by linarith only [hh]) le_rfl
  have hi : Continuous (fun y => likelihood d a (x * y)) :=
    (continuous_likelihood _ _).comp (by fun_prop)
  have he : volume.real (Icc (1 - δ) 1) = δ := by
    rw [Real.volume_real_Icc, sub_sub_cancel, max_eq_left hp.le]
  unfold slice
  refine le_trans ?_ (setIntegral_mono_set hi.integrableOn_Icc
    (ae_of_all _ fun _ => (likelihood_pos _ _ _).le) (ae_of_all _ fun _ => @hs _))
  have hv := setIntegral_mono_on (μ := volume) continuous_const.integrableOn_Icc
    hi.integrableOn_Icc measurableSet_Icc (fun y hy => likelihood_shrink (d := d) (a := a) hx hy)
  rwa [setIntegral_const, he, smul_eq_mul] at hv

theorem factor_floor (d : ι → ℝ) (a : ι → Bool) :
    1 ≤ 2 * Real.exp 1 * (1 + |score d 0 a|) * factor (likelihood d a) := by
  have hc := continuous_likelihood d a
  have hd := direct_pos hc (likelihood_pos d a)
  have hh := setIntegral_mono_on (μ := volume)
    ((hc.integrableOn_Icc.const_mul (Real.exp (-1))).const_mul (1 + |score d 0 a|)⁻¹)
    (continuous_slice hc).integrableOn_Icc measurableSet_Icc (fun _ hx => slice_floor d a hx)
  rw [integral_const_mul, integral_const_mul, Real.exp_neg, ← mul_assoc, ← mul_inv,
    inv_mul_le_iff₀ (by positivity)] at hh
  rw [factor, ← mul_div_assoc, le_div_iff₀ hd]
  simp only [direct, latent, Pi.one_apply, one_mul]
  linarith only [hh]

private theorem score_exp {z t : ℝ} (ht : 1 ≤ t) :
    1 + |z| * √t ≤ 5 * t * Real.exp (z ^ 2 / 8) := by
  have hh := Real.add_one_le_exp (z ^ 2 / 8)
  have hx : |z| ≤ 4 * Real.exp (z ^ 2 / 8) := by
    nlinarith only [hh, sq_nonneg (|z| - 1), sq_abs z]
  have hs : √t ≤ t := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have he := Real.one_le_exp (show 0 ≤ z ^ 2 / 8 by positivity)
  linarith only [one_le_mul_of_one_le_of_one_le ht he,
    mul_le_mul hx hs (Real.sqrt_nonneg _) (by positivity)]

theorem factor_exp_floor (ht : 30 ≤ time d) (ha : allowance (time d) ≤ time d)
    (a : ι → Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    1 + ρ * allowance (time d) ≤ time d ^ 3 * Real.exp (tilt d a ^ 2 / 8) *
      (1 + ρ * factor (likelihood d a)) := by
  have ht' : 1 ≤ time d := by linarith
  have hp := time_pos d
  have hf := (factor_pos (continuous_likelihood d a) (likelihood_pos _ _)).le
  have he := Real.one_le_exp (show 0 ≤ tilt d a ^ 2 / 8 by positivity)
  have hx := score_exp (z := tilt d a) ht'
  rw [show |tilt d a| * √(time d) = |score d 0 a| by
    rw [tilt, abs_div, abs_of_pos (root_pos _)]
    exact div_mul_cancel₀ _ (root_pos _).ne'] at hx
  have hh : allowance (time d) ≤
      time d ^ 3 * Real.exp (tilt d a ^ 2 / 8) * factor (likelihood d a) := by
    refine ha.trans ((le_mul_of_one_le_right hp.le (factor_floor d a)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hf
    have hm := mul_le_mul (show 2 * Real.exp 1 ≤ 6 by linarith only [Real.exp_one_lt_d9])
      hx (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left hm hp.le,
      mul_le_mul_of_nonneg_right ht
        (show 0 ≤ time d ^ 2 * Real.exp (tilt d a ^ 2 / 8) by positivity)]
  rw [mul_add, mul_one, mul_left_comm _ ρ]
  exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ht') he)
    (mul_le_mul_of_nonneg_left hh hρ)

end Rati.SLT.DiscountProbe.Local
