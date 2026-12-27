/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateSavings

/-!
# Keeping the same mark cannot witness a larger loss
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData)

theorem two_floor {x : ℝ} (low : l.low ≤ x) : 5/8*l.q ≤ l.t*l.t*x := by
  have e : two l.q = l.t*l.t*l.low := by
    simp only [two,LawData.low,s,t,sq]
    ring
  exact (two_lb l.small).trans (e.trans_le
    (mul_le_mul_of_nonneg_left low (mul_self_nonneg _)))

theorem line_floor {x : ℝ} (p : l.low ≤ x) (v : x ≤ l.middle) :
    5/8*l.q ≤ l.line x := by
  have d : 3/2*l.q ≤ l.s - x + l.t*l.t*x := by
    have a : 3/2 ≤ (1+l.t)*(1-x) := by
      refine le_trans (b := ((1:ℝ)+17/20)*(1-3/17)) (by norm_num)
        (mul_le_mul (by linarith only [l.tmin]) (sub_le_sub_left (v.trans l.middle_small) _)
          (by norm_num) (by linarith only [l.tpos]))
    have u := mul_le_mul_of_nonneg_left a l.qpos.le
    have w : l.q*(1+l.t)*(1-x) = l.s-x+l.t*l.t*x := by
      rw [← s_eq,s]
      ring
    linarith only [w,u]
  rw [l.line_eq]
  linarith only [mul_le_mul_of_nonneg_left d l.a0,
    mul_le_mul_of_nonneg_left (l.two_floor p) l.c0,
    mul_le_mul_of_nonneg_right l.ba l.qpos.le,
    congrArg (fun v => v*l.q) l.total]

theorem right_floor : 5/8*l.q ≤ l.rightCost := by
  have p : 5/4*l.q ≤ l.s-l.highMark+l.t*l.t*l.highMark := by
    have a : 5/4 ≤ (1+l.t)*(1-l.highMark) := by
      refine le_trans (b := ((1:ℝ)+17/20)*(1-3/10)) (by norm_num)
        (mul_le_mul (by linarith only [l.tmin]) (sub_le_sub_left l.high_small _)
          (by norm_num) (by linarith only [l.tpos]))
    have w : l.q*(1+l.t)*(1-l.highMark) = l.s-l.highMark+l.t*l.t*l.highMark := by
      rw [← s_eq,s]
      ring
    linarith only [w,mul_le_mul_of_nonneg_left a l.qpos.le]
  have d : 5/4*l.q ≤ l.t*l.highMark := by
    have u : 5/4 ≤ 2*l.t*l.t := by nlinarith only [l.tmin,sq_nonneg (l.t-17/20)]
    rw [highMark]
    linarith only [mul_le_mul_of_nonneg_right u l.qpos.le]
  rw [rightCost,l.line_eq]
  linarith only [mul_le_mul_of_nonneg_left p l.a0,mul_le_mul_of_nonneg_left d l.b0,
    mul_le_mul_of_nonneg_left (l.two_floor (l.low_lt.trans l.middle_lt).le) l.c0,
    congrArg (fun v => v*l.q) l.total]

theorem floor_loss (flag : Bool) : 5/8*l.q ≤ l.loss flag := by
  rw [loss]
  refine le_min ?_ (le_min (l.line_floor l.low_lt.le le_rfl) l.right_floor)
  apply le_trans (l.line_floor le_rfl l.low_lt.le)
  apply le_add_of_nonneg_right
  have d : l.t*l.low ≤ l.q := (mul_le_mul_of_nonneg_left l.low_lt.le l.tpos.le).trans_eq
    l.middle_eq
  split
  · exact le_rfl
  exact mul_nonneg l.b0 (sub_nonneg.mpr d)

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
