/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateCosts

/-!
# Why disagreement helps only at intermediate uncertainty
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData)

theorem affordable {f : Bool} (p : (if f then 0 else -(l.t * l.b)) ≤ l.tilt) :
    l.middleCost ≤ l.leftCost f := by
  rw [← sub_nonpos,l.middle_left]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p) (sub_nonneg.mpr l.low_lt.le)

theorem left_best {f : Bool} (p : l.tilt ≤ if f then 0 else -(l.t * l.b)) :
    l.loss f = l.leftCost f := by
  have a : l.leftCost f ≤ l.middleCost := by
    rw [← sub_nonneg,l.middle_left]
    exact mul_nonneg (sub_nonneg.mpr p) (sub_nonneg.mpr l.low_lt.le)
  have d := mul_nonneg l.tpos.le l.b0
  have b : l.tilt ≤ l.t * l.b := p.trans (by split <;> linarith only [d])
  have k : l.middleCost ≤ l.rightCost := by
    rw [← sub_nonneg,l.right_middle]
    exact mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr l.middle_lt.le)
  exact min_eq_left (le_min a (a.trans k))

theorem middle_best {f : Bool} (p : (if f then 0 else -(l.t * l.b)) ≤ l.tilt)
    (q : l.tilt ≤ l.t * l.b) : l.loss f = l.middleCost := by
  have b : l.middleCost ≤ l.rightCost := by
    rw [← sub_nonneg,l.right_middle]
    exact mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr l.middle_lt.le)
  exact (min_eq_right ((min_le_left _ _).trans (l.affordable p))).trans (min_eq_left b)

theorem right_best (f : Bool) (q : l.t * l.b ≤ l.tilt) : l.loss f = l.rightCost := by
  have d := mul_nonneg l.tpos.le l.b0
  have a : (if f then 0 else -(l.t * l.b)) ≤ l.tilt := by split <;> linarith only [d,q]
  have b : l.rightCost ≤ l.middleCost := by
    rw [← sub_nonpos,l.right_middle]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr q) (sub_nonneg.mpr l.middle_lt.le)
  exact (min_eq_right ((min_le_left _ _).trans (l.affordable a))).trans (min_eq_right b)

/-- Difference between stopping (or simultaneous marks) and
flagging a disagreement on the rare face. -/
theorem savings :
    l.loss false - l.loss true = (l.middle-l.low)*min (l.t * l.b) (max 0 (-l.tilt)) := by
  have d := mul_nonneg l.tpos.le l.b0
  rcases le_total 0 l.tilt with a|a
  · rw [max_eq_left (by linarith only [a]),min_eq_right d,mul_zero]
    have e (f : Bool) : l.loss f = min l.middleCost l.rightCost :=
      min_eq_right ((min_le_left _ _).trans (l.affordable (by split <;> linarith only [a,d])))
    rw [e,e,sub_self]
  rw [max_eq_right (by linarith only [a]),l.left_best (f := true) a]
  rcases le_total (-(l.t * l.b)) l.tilt with p|p
  · rw [l.middle_best (f := false) p (a.trans d),min_eq_right (by linarith only [p]),
      l.middle_left]
    simp [mul_comm]
  rw [l.left_best (f := false) p,min_eq_left (by linarith only [p])]
  simp only [leftCost,Bool.false_eq_true,↓reduceIte]
  linarith only [congrArg (fun y => l.b*y) l.middle_eq]

theorem prefer : l.loss true < l.loss false ↔ l.tilt < 0 ∧ l.c < 1 := by
  rw [← sub_pos,l.savings,mul_pos_iff_of_pos_left (sub_pos.mpr l.low_lt),lt_min_iff,
    mul_pos_iff_of_pos_left l.tpos,l.bpos,lt_max_iff]
  simp [and_comm]

theorem never_worse : l.loss true ≤ l.loss false := by
  rw [← sub_nonneg,l.savings]
  exact mul_nonneg (sub_nonneg.mpr l.low_lt.le)
    (le_min (mul_nonneg l.tpos.le l.b0) (le_max_left _ _))

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
