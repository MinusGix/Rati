/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A Laplace integral with reciprocal loss

For u > 1 with density exp(1-u), the integral of exp(-r²/u) is
asymptotic to √(πr) exp(1-2r). Its main contribution comes from
u within order √r of r. The minimizing location itself diverges.
-/

noncomputable section
namespace Rati.SLT.InverseLaplace

open Filter MeasureTheory Set
open scoped Topology

def transform (r : ℝ) := ∫ u in Ioi (1 : ℝ), Real.exp (1 - u - r ^ 2 / u)

def profile (w t : ℝ) :=
  if 1 < w * t + w ^ 2 then Real.exp (-(t ^ 2 / (1 + t / w))) else 0

def shape (w : ℝ) := ∫ t, profile w t

private def bound (t : ℝ) :=
  Real.exp (-(1 / 2) * t ^ 2) + (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-(1 / 2) * u)) t

private theorem bound_integrable : Integrable bound :=
  (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).add
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).integrable_indicator
      measurableSet_Ioi)

private theorem scale_pos {w t : ℝ} (hw : 1 ≤ w) (ht : 1 < w * t + w ^ 2) :
    0 < 1 + t / w := by
  rw [← mul_pos_iff_of_pos_left (by nlinarith : 0 < w),
    mul_add, mul_one, mul_div_cancel₀ _ (by linarith : w ≠ 0)]
  nlinarith

private theorem profile_bound {w : ℝ} (hw : 1 ≤ w) (t : ℝ) :
    ‖profile w t‖ ≤ bound t := by
  have hp : 0 < w := by linarith
  have he : 0 ≤ (Ioi (0 : ℝ)).indicator (fun u => Real.exp (-(1 / 2) * u)) t :=
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  rw [profile, bound]
  split_ifs with ht
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hd := scale_pos hw ht
    rcases le_total t 1 with h | h
    · refine le_add_of_le_of_nonneg (Real.exp_le_exp.mpr ?_) he
      rw [neg_mul, neg_le_neg_iff, le_div_iff₀ hd]
      have hu : 1 + t / w ≤ 2 := by linarith [(div_le_one hp).mpr (h.trans hw)]
      nlinarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
    · have ht' : 0 < t := zero_lt_one.trans_le h
      rw [indicator_of_mem (show t ∈ Ioi 0 from ht')]
      refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
      rw [neg_mul, neg_le_neg_iff, le_div_iff₀ hd]
      have hu : 1 + t / w ≤ 2 * t := by
        linarith [div_le_self ht'.le hw]
      nlinarith only [mul_le_mul_of_nonneg_left hu ht'.le]
  · rw [norm_zero]
    exact add_nonneg (Real.exp_pos _).le he

theorem profile_limit (t : ℝ) :
    Tendsto (fun w => profile w t) atTop (𝓝 (Real.exp (-(t ^ 2)))) := by
  have h := tendsto_const_nhds (x := t) |>.div_atTop (tendsto_id (α := ℝ))
  have ht := ((tendsto_const_nhds (x := t ^ 2)).div (h.const_add 1) (by norm_num)).neg.rexp
  rw [add_zero, div_one] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (1 - t)] with w hw hw'
  rw [profile, ite_eq_left (show 1 < w * t + w ^ 2 by nlinarith)]
  rfl

theorem shape_limit : Tendsto shape atTop (𝓝 (Real.sqrt Real.pi)) := by
  have h := tendsto_integral_filter_of_dominated_convergence bound
    (F := profile) (f := fun t => Real.exp (-(t ^ 2))) (l := atTop)
    (Eventually.of_forall fun w =>
      (show Measurable (profile w) by
        unfold profile
        exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
          (by fun_prop) measurable_const).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun _ hw => Eventually.of_forall (profile_bound hw))
    bound_integrable (Eventually.of_forall profile_limit)
  have he := integral_gaussian 1
  simp only [neg_one_mul, div_one] at he
  rw [he] at h
  exact h

private theorem translate {w : ℝ} (hw : 0 < w) (t : ℝ) :
    (Ioi (1 : ℝ)).indicator (fun u => Real.exp (1 - u - (w ^ 2) ^ 2 / u)) (w * t + w ^ 2) =
      Real.exp (1 - 2 * w ^ 2) * profile w t := by
  by_cases ht : 1 < w * t + w ^ 2
  · rw [indicator_of_mem (show w * t + w ^ 2 ∈ Ioi 1 from ht), profile, ite_eq_left ht,
      ← Real.exp_add]
    have hs : w + t ≠ 0 := by
      intro hs
      rw [show t = -w by linarith] at ht
      nlinarith
    congr 1
    rw [show w * t + w ^ 2 = w * (w + t) by ring,
      show 1 + t / w = (w + t) / w by rw [add_div, div_self hw.ne']]
    field_simp
    ring
  · rw [indicator_of_notMem (show w * t + w ^ 2 ∉ Ioi 1 from ht),
      profile, ite_eq_right ht, mul_zero]

theorem transform_eq {r : ℝ} (hr : 0 < r) :
    transform r = Real.sqrt r * Real.exp (1 - 2 * r) * shape (Real.sqrt r) := by
  let w := Real.sqrt r
  have hw : 0 < w := Real.sqrt_pos_of_pos hr
  let f := (Ioi (1 : ℝ)).indicator (fun u => Real.exp (1 - u - (w ^ 2) ^ 2 / u))
  have h : (∫ t, f (w * t + w ^ 2)) = w⁻¹ * transform (w ^ 2) := by
    rw [Measure.integral_comp_mul_left (fun x => f (x + w ^ 2)),
      integral_add_right_eq_self, abs_of_pos (inv_pos.mpr hw), smul_eq_mul]
    unfold f transform
    rw [integral_indicator measurableSet_Ioi]
  have he (t : ℝ) : f (w * t + w ^ 2) = Real.exp (1 - 2 * w ^ 2) * profile w t :=
    translate hw t
  simp_rw [he, integral_const_mul, show w ^ 2 = r from Real.sq_sqrt hr.le] at h
  change transform r = w * _ * ∫ t, profile w t
  rw [mul_assoc, h, mul_inv_cancel_left₀ hw.ne']

theorem transform_limit :
    Tendsto (fun r => transform r / (Real.sqrt r * Real.exp (1 - 2 * r)))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
  refine (shape_limit.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [Function.comp_apply, transform_eq hr, mul_div_cancel_left₀ _ (by positivity)]

end Rati.SLT.InverseLaplace
