/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalLog
import RatiSLT.NormalOrder

/-! # The Gaussian log moment at large displacement

Clip the logarithm on the unit interval. The translated clipped
function differs from log z by an integrably dominated term.
The omitted singular part is exponentially small under the shift.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology
open ProbabilityTheory Real
variable {x y z : ℝ}

private def clipped (x : ℝ) := log (max 1 |x|)

private theorem clipped_eq (hx : 1 ≤ |x|) : clipped x = log x := by
  rw [clipped, max_eq_right hx, log_abs]

private theorem clipped_obs : Observable clipped := by
  apply Observable.of_polynomial (k := 1) (C := 1)
  · unfold clipped
    fun_prop
  · exact (show Continuous clipped by
      unfold clipped
      exact (continuous_const.max continuous_abs).log (fun _ => by positivity)).integrableOn_Icc
  intro u hu
  rw [clipped, max_eq_right hu.le, abs_of_nonneg (log_nonneg hu.le), one_mul, pow_one]
  exact log_le_self (abs_nonneg _)

private theorem log_diff {a b : ℝ} (hb : 1 ≤ b) (ha : 1 ≤ a) {d : ℝ}
    (hd : 0 ≤ d) (he : a ≤ b + d) : log a - log b ≤ d := by
  have hp := zero_lt_one.trans_le hb
  rw [← log_div (zero_lt_one.trans_le ha).ne' hp.ne']
  refine (log_le_sub_one_of_pos (div_pos (zero_lt_one.trans_le ha) hp)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hp]
  linarith only [he, le_mul_of_one_le_right hd hb]

private theorem clipped_bound (hz : 1 ≤ z) (u : ℝ) :
    ‖clipped (u + z) - log z‖ ≤ |u| := by
  have ha := abs_add_le u z
  have hb := abs_add_le (u + z) (-u)
  rw [abs_of_nonneg (zero_le_one.trans hz)] at ha
  rw [add_right_comm, add_neg_cancel, zero_add, abs_of_nonneg (zero_le_one.trans hz),
    abs_neg] at hb
  rw [norm_eq_abs, abs_sub_le_iff]
  exact ⟨log_diff hz (le_max_left _ _) (abs_nonneg _) (max_le
    (hz.trans (le_add_of_nonneg_right (abs_nonneg _))) (ha.trans_eq (add_comm _ _))),
    log_diff (le_max_left _ _) hz (abs_nonneg _)
      (hb.trans (add_le_add (le_max_right _ _) le_rfl))⟩

private theorem clipped_point (u : ℝ) :
    Tendsto (fun z => clipped (u + z) - log z) atTop (𝓝 0) := by
  have he := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (show Tendsto (fun z : ℝ => u / z + 1) atTop (𝓝 1) by
      simpa using ((tendsto_const_nhds (x := u)).div_atTop tendsto_id).add_const 1)
  rw [log_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (1 - u)] with z hz hh
  have hu : 1 ≤ u + z := by linarith only [hh]
  rw [Function.comp_apply, clipped_eq (hu.trans (le_abs_self _)),
    ← log_div (zero_lt_one.trans_le hu).ne' hz.ne', add_div, div_self hz.ne']

private theorem clipped_limit :
    Tendsto (fun z => (∫ u, clipped u ∂gaussianReal z 1) - log z) atTop (𝓝 0) := by
  let F := fun z u => clipped (u + z) - log z
  have hm (z) : Measurable (F z) :=
    (clipped_obs.measurable.comp (measurable_id'.add measurable_const)).sub measurable_const
  have hi : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 1 (by simp)).integrable le_rfl |>.abs
  have he := tendsto_integral_filter_of_dominated_convergence (F := F) (f := fun _ => 0)
    _ (Eventually.of_forall fun z => (hm z).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun z hz => ae_of_all _ (clipped_bound hz))
    hi (ae_of_all _ clipped_point)
  rw [integral_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with z hz
  have hu := hi.mono' (hm z).aestronglyMeasurable (ae_of_all _ (clipped_bound hz))
  have hv : Integrable (fun u => clipped (u + z)) (gaussianReal 0 1) := by
    refine (hu.add (integrable_const (log z))).congr (ae_of_all _ fun u => ?_)
    exact sub_add_cancel _ _
  have hh := gaussianReal_map_add_const (μ := 0) (v := 1) z
  rw [zero_add] at hh
  unfold F
  rw [integral_sub hv (integrable_const _), integral_const, probReal_univ, one_smul,
    ← hh, integral_map (by fun_prop) clipped_obs.measurable.aestronglyMeasurable]

private def remainder (z u : ℝ) :=
  log u * LogScale.kernel z u - clipped u * LogScale.kernel z u

private theorem integrable_remainder (z : ℝ) : Integrable (remainder z) :=
  (log_observable.kernel le_rfl).sub (clipped_obs.kernel le_rfl)

private theorem clipping_error :
    Tendsto (fun z => (∫ u, log u ∂gaussianReal z 1) - ∫ u, clipped u ∂gaussianReal z 1)
      atTop (𝓝 0) := by
  have he := (gaussian_tail 1).mul_const (∫ u, |remainder 0 u|)
  rw [zero_mul] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop 0] with z hz
  have hb (u) : |remainder z u| ≤ exp (z * 1) * |remainder 0 u| := by
    rcases le_total 1 |u| with hu | hu
    · simp only [remainder, clipped_eq hu, sub_self, abs_zero, mul_zero, le_refl]
    have hh : remainder z u = exp (z * u) * remainder 0 u := by
      simp only [remainder, LogScale.kernel, zero_mul, exp_zero, sub_eq_add_neg, exp_add]
      ring
    rw [hh, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_abs_self u |>.trans hu) hz)) (abs_nonneg _)
  have hi := integral_mono (integrable_remainder z).abs
    ((integrable_remainder 0).abs.const_mul _) hb
  have hh := (norm_integral_le_integral_norm (remainder z)).trans hi
  have hf : (∫ u, remainder z u) =
      (∫ u, log u * LogScale.kernel z u) - ∫ u, clipped u * LogScale.kernel z u :=
    integral_sub (log_observable.kernel le_rfl) (clipped_obs.kernel le_rfl)
  rw [hf,
    kernel_integral_eq, kernel_integral_eq, ← mul_sub, norm_mul, norm_of_nonneg (mass_pos z).le,
    integral_const_mul] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ (mass_pos _), mul_comm]
  exact hh

theorem logShift_tail :
    Tendsto (fun z => logShift z - 2 * log z) atTop (𝓝 0) := by
  have he := (clipping_error.add clipped_limit).const_mul 2
  simpa only [add_zero, mul_zero, sub_add_sub_cancel, mul_sub, logShift] using he

end Rati.SLT.DiscountProbe.Local
