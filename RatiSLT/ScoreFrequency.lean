/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ActionShift

/-! # A one-sided frequency estimate for a random threshold

An average score test over the interval of radius m can
lose at most d plus the second moment divided by m in
frequency, compared with the noiseless switch.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

theorem raw_step_integral (hm : 0 ≤ m) (x : ℝ) :
    (∫ t in -m..m, scoreStep x t) = m - stepCut m x := by
  have he : scoreStep x = (Ioi (-x)).indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp only [indicator, mem_Ioi, scoreStep]
    split_ifs <;> linarith
  rw [he, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi, stepCut]
  rcases le_total (max (-m) (-x)) m with ha|ha
  · rw [min_eq_right ha, ← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [min_eq_left ha, Ioc_eq_empty ha.not_gt, setIntegral_empty, sub_self]

theorem stepCut_floor (hm : 0 < m) (hd : 0 ≤ d) (x : ℝ) :
    m - stepCut m (x + d) ≤ m + x + d + x ^ 2 * m⁻¹ := by
  rcases le_total (-(x + d)) m with h|h
  · have he : -(x + d) ≤ stepCut m (x + d) := le_min h (le_max_right _ _)
    linarith only [he, mul_nonneg (sq_nonneg x) (inv_pos.mpr hm).le]
  rw [stepCut, min_eq_left (h.trans (le_max_right _ _)), sub_self, ← div_eq_mul_inv]
  field_simp
  nlinarith only [mul_nonneg (by linarith : 0 ≤ -x)
    (by linarith : 0 ≤ -x - m), mul_pos hm hm, mul_nonneg hd hm.le]

theorem UnitScore.frequency (h : UnitScore p X K) (hm : 0 < m) (hd : 0 ≤ d) :
    (∫ t in -m..m, scoreCDF p X (t + d)) ≤ m + d + m⁻¹ := by
  have he : (fun t => scoreCDF p X (t + d)) =
      fun t => p.expect fun y => scoreStep (X y + d) t := by
    funext t
    refine congrArg p.expect (funext fun y => ?_)
    rw [scoreStep, scoreStep, show X y + (t + d) = X y + d + t by ring]
  rw [he]
  unfold ProbDist.expect
  rw [intervalIntegral.integral_finsetSum
    (f := fun y t => p y * scoreStep (X y + d) t)
    (fun y _ => (scoreStep_mono (X y + d)).intervalIntegrable.const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul, raw_step_integral hm.le]
  refine (p.expect_mono (fun y => stepCut_floor hm hd (X y))).trans_eq ?_
  rw [ProbDist.expect_add, ProbDist.expect_add, ProbDist.expect_add, ProbDist.expect_const,
    ProbDist.expect_const, ProbDist.expect_mul_const, h.mean, h.second, add_zero, one_mul]

end Rati.SLT.Switch
