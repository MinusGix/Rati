/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherRegular
import RatiSLT.LocalMass

/-! # Pointwise normal limit and a global Gaussian envelope

Use the one-step center and the square root of Fisher information
as local coordinates. The interval restriction is eventually inactive
at every fixed local point. For domination it is retained.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Fisher
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w x y z r b c : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool} {n : ℕ}
  {g f : ℝ → ℝ}

def point (d : ι → ℝ) (a : ι → Bool) (u z : ℝ) :=
  center d a u + z / √(information d u)

def kernel (d : ι → ℝ) (a : ι → Bool) (u : ℝ) (f : ℝ → ℝ) (z : ℝ) :=
  ProductModel.unitInterval.indicator (fun v => f v * likelihood d a v)
    (point d a u z) / likelihood d a (center d a u)

theorem measurable_kernel (d : ι → ℝ) (a : ι → Bool) (u : ℝ) (hf : Measurable f) :
    Measurable (kernel d a u f) :=
  (((hf.mul (continuous_likelihood d a).measurable).indicator measurableSet_Icc).comp
    (show Continuous (point d a u) by unfold point; fun_prop).measurable).div_const _

theorem ratio (d : ι → ℝ) (a : ι → Bool) (u z : ℝ) :
    likelihood d a (point d a u z) / likelihood d a (center d a u) =
      exp (score d (center d a u) a / √(information d u) * z -
        divergence d (center d a u) (point d a u z)) := by
  rw [likelihood_ratio, point, add_sub_cancel_left, div_mul_eq_mul_div, mul_div_assoc]

theorem scale (hi : 0 < information d u) (a : ι → Bool) (z : ℝ) :
    information d u * (point d a u z - center d a u) ^ 2 = z ^ 2 := by
  rw [point, add_sub_cancel_left, div_pow, sq_sqrt hi.le, mul_div_cancel₀ _ hi.ne']

theorem lower (hd : ∀ i, |d i| ≤ 1) (hi : 0 < information d u)
    (hc : |center d a u| ≤ 1) (hz : |point d a u z| ≤ 1) :
    curvature * z ^ 2 ≤ divergence d (center d a u) (point d a u z) := by
  refine le_trans ?_ (divergence_bounds hd hc hz).1
  rw [← scale hi a z, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (information_le_strength _ _) curvature_pos.le) (sq_nonneg _)

theorem local_error (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) (hi : 0 < information d u)
    (a : ι → Bool) (z : ℝ) :
    |divergence d (center d a u) (point d a u z) - z ^ 2 / 2| ≤
      (|center d a u - u| + |point d a u z - u|) * (z ^ 2 / (2 * curvature)) := by
  have he := divergence_error hd u (center d a u) (point d a u z)
  rw [scale hi, mul_assoc] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [le_div_iff₀' (mul_pos zero_lt_two curvature_pos), ← mul_assoc, ← scale hi a z]
  exact mul_le_mul_of_nonneg_right (information_lower hd hu) (sq_nonneg _)

namespace Regular
variable (h : Regular D A u)
include h

theorem point_limit (z : ℝ) :
    Tendsto (fun n => point (D n) (A n) u z) atTop (𝓝 u) := by
  simpa only [point, add_zero] using h.center_limit.add (h.root_top.const_div_atTop z)

theorem divergence_limit (z : ℝ) :
    Tendsto (fun n => divergence (D n) (center (D n) (A n) u) (point (D n) (A n) u z))
      atTop (𝓝 (z ^ 2 / 2)) := by
  have he := ((h.center_limit.sub_const u).abs.add
    (((h.point_limit z).sub_const u).abs)).mul_const (z ^ 2 / (2 * curvature))
  rw [sub_self, abs_zero, zero_add, zero_mul] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ he
  filter_upwards [h.positive] with n hn
  rw [Real.norm_eq_abs]
  exact local_error (h.bounded n) h.interior.le hn _ _

theorem kernel_limit (hf : ContinuousAt f u) (z : ℝ) :
    Tendsto (fun n => kernel (D n) (A n) u f z) atTop (𝓝 (f u * LogScale.kernel 0 z)) := by
  have ht := (hf.tendsto.comp (h.point_limit z)).mul
    (((h.score_limit.mul_const z).sub (h.divergence_limit z)).rexp)
  refine ht.congr' ?_
  filter_upwards [(h.point_limit z).abs.eventually (gt_mem_nhds h.interior)] with n hn
  have hp : point (D n) (A n) u z ∈ ProductModel.unitInterval := abs_le.mp hn.le
  rw [kernel, indicator_of_mem hp, mul_div_assoc, ratio]
  rfl

theorem envelope {M : ℝ} (hf : ∀ x ∈ ProductModel.unitInterval, |f x| ≤ M) :
    ∀ᶠ n in atTop, ∀ z, |kernel (D n) (A n) u f z| ≤ M * LogScale.envelope curvature 1 z := by
  have hm : 0 ≤ M := (abs_nonneg _).trans (hf u (abs_le.mp h.interior.le))
  have hs := h.score_limit.abs
  rw [abs_zero] at hs
  filter_upwards [h.positive, h.center_interior, hs.eventually (gt_mem_nhds zero_lt_one)]
    with n hn hc hb z
  by_cases hz : point (D n) (A n) u z ∈ ProductModel.unitInterval
  · rw [kernel, indicator_of_mem hz, mul_div_assoc, abs_mul, ratio]
    exact mul_le_mul (hf _ hz) (LogScale.envelope_bound curvature_pos hb.le
      (lower (h.bounded n) hn hc.le (abs_le.mpr hz))) (abs_nonneg _) hm
  rw [kernel, indicator_of_notMem hz, zero_div, abs_zero]
  unfold LogScale.envelope
  positivity

end Regular
end Rati.SLT.DiscountProbe.Fisher
