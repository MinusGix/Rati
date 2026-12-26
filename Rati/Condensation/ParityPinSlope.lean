/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySplitEntropy

/-!
# Slope estimates on the quadratic neighborhood

All singular terms are multiples of the same logarithm. Its variation
is small across the two flags, and its product with the pinned mass is
bounded uniformly all the way to independence.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {x y : ℝ}

theorem Near.of_pin (n : Noise) : Near n (pinMass n) := by
  rw [Near,sub_self,abs_zero]
  positivity

namespace Near
variable (hx : Near n x) (h : High n)
include hx h

theorem bounds : x ∈ Icc (0 : ℝ) 0.02 := ⟨(hx.pos h).le,hx.small h⟩

theorem quarter : x ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hx.pos h,(hx.small h).trans (by norm_num)⟩

theorem slope : 3.79 ≤ sideSlope n x ∧ -log x - 0.11 ≤ sideSlope n x ∧
    sideSlope n x ≤ -log x := by
  have a := h.slope_range (hx.unit h) (by norm_num) (d := 0.11) (by norm_num)
  exact ⟨by linarith only [a.1,log_small_cap,log_le_log (hx.pos h) (hx.small h)],a⟩

theorem adjust : x ≤ adjustment n x ∧ adjustment n x ≤ 0.024 := by
  obtain ⟨a,b⟩ := h.adjust (hx.bounds h) (by norm_num)
  exact ⟨a,by linarith only [b,hx.small h]⟩

theorem log_mass : pinMass n * -log x ≤ 0.074 := by
  have p := h.pinMass_pos
  have b := log_le_log (mul_pos (by norm_num) p) (hx.range h).1
  rw [log_mul (by norm_num) p.ne'] at b
  have l := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 0.93)
  linarith only [h.pinMass_log,h.pinMass_small,mul_le_mul_of_nonneg_left b p.le,
    mul_le_mul_of_nonneg_left l p.le]

theorem log_diff (hy : Near n y) : |log x - log y| ≤ 0.15 := by
  apply log_dist (mul_pos (by norm_num) h.pinMass_pos) (hx.range h).1 (hy.range h).1
  have p := mul_le_mul_of_nonneg_right h.pinMass_small h.pinMass_pos.le
  rw [abs_le]
  constructor <;> linarith only [p,h.pinMass_pos,(abs_le.mp hx).1,(abs_le.mp hx).2,
    (abs_le.mp hy).1,(abs_le.mp hy).2]

theorem slope_diff (hy : Near n y) : |sideSlope n x - sideSlope n y| ≤ 0.175 := by
  rw [sideSlope_eq n (hx.pos h),sideSlope_eq n (hy.pos h),abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (hx.log_diff h hy)
  constructor <;> linarith only [a,b,(hx.adjust h).1,(hx.adjust h).2,(hy.adjust h).1,
    (hy.adjust h).2,hx.pos h,hy.pos h]

theorem mark_slope : 0 ≤ markSlope n x ∧ pinMass n * markSlope n x ≤ 0.104 := by
  have b := add_pos zero_lt_one (corr_pos n)
  have p := hx.pos h
  have t : (1+corr n)*x ≤ 1/2 := by
    linarith only [hx.small h,mul_le_mul_of_nonneg_right h.bound p.le]
  have l := mul_pos b p
  have m : binSlope ((1+corr n)*x) ≤ -log x := by
    rw [binSlope]
    linarith only [log_nonpos (by linarith : 0 ≤ 1-(1+corr n)*x) (sub_le_self _ l.le),
      log_le_log p (show x ≤ (1+corr n)*x by linarith only [mul_nonneg (corr_pos n).le p.le])]
  have z : 0 ≤ binSlope ((1+corr n)*x) := sub_nonneg.mpr (log_le_log l (by linarith))
  rw [markSlope]
  refine ⟨mul_nonneg b.le z,?_⟩
  linarith only [hx.log_mass h,mul_le_mul_of_nonneg_left m h.pinMass_pos.le,
    mul_le_mul_of_nonneg_right h.bound (mul_nonneg h.pinMass_pos.le z)]

theorem mark_residual :
    |markCost n x - pinMass n * markSlope n x| ≤ 0.038 := by
  have t : markCost n x - x * markSlope n x = -log (1-(1+corr n)*x) := by
    rw [markCost,markSlope,binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold negMulLog
    ring
  have a := mul_le_mul_of_nonneg_left (hx.mark_slope h).2 h.pinMass_pos.le
  have p := mul_pos (add_pos zero_lt_one (corr_pos n)) (hx.pos h)
  have l := log_nonpos (miss_pos n (Ioc_subset_Icc_self (hx.quarter h))).le (sub_le_self _ p.le)
  rw [abs_le]
  constructor <;> linarith only [a,t,l,h.miss_log (hx.unit h),h.pinMass_small,
    mul_le_mul_of_nonneg_right (abs_le.mp hx).1 (hx.mark_slope h).1,
    mul_le_mul_of_nonneg_right (abs_le.mp hx).2 (hx.mark_slope h).1]

theorem mark_upper : markCost n x ≤ 0.142 := by
  linarith only [(abs_le.mp (hx.mark_residual h)).2,(hx.mark_slope h).2]

theorem right_slope : 3.68 ≤ sideSlope n x - pinMass n * markSlope n x := by
  linarith only [(hx.slope h).1,(hx.mark_slope h).2]

theorem gain_upper (hy : Near n y) : marginalGain n x y ≤ 1.05 * information n :=
  gain_cap n (Ioc_subset_Icc_self (hx.quarter h)) (hy.bounds h) (by norm_num) inner_window.gain

theorem gap (hy : Near n y) :
    |marginalGain n y x - marginalGain n (pinMass n) y| ≤ 22.4 * information n * pinMass n ^ 2 := by
  refine (gain_diff h (hy.bounds h) (hx.bounds h) ((of_pin n).bounds h) (hy.bounds h)).trans ?_
  have b : |x-y| ≤ 8 * pinMass n ^ 2 := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,
      (abs_le.mp hy).1,(abs_le.mp hy).2]
  linarith only [mul_le_mul_of_nonneg_left b (info_pos n).le,
    mul_le_mul_of_nonneg_left (show |y - pinMass n| ≤ _ from hy) (info_pos n).le]

end Near

end Rati.Condensation.NoisyParity.Masks.Weak
