/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateLaw

/-!
# Three simulators and their exact worst losses
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData

variable (l : LawData)

/-- Simulated mass on nonempty answers after seeing no marks.
At low the two agreement errors balance. At middle the simulated
mass in a disagreement row reaches q. At highMark both symmetric
answers reach their capacity in the opposite agreement. -/
def low := l.s/(1+l.t*l.t)
def middle := l.q/l.t
def highMark := 2*l.t*l.q

theorem low_eq : (1+l.t*l.t)*l.low = l.s :=
  mul_div_cancel₀ _ (by have := l.tpos; positivity)

theorem middle_eq : l.t*l.middle = l.q := mul_div_cancel₀ _ l.tpos.ne'

theorem low_pos : 0 < l.low := by
  have := l.qpos
  have := l.tpos
  rw [low,s_eq]
  positivity

theorem left_slack : l.q-l.t*l.low = l.q^2/(1+l.t*l.t) := by
  have p := l.tpos
  rw [eq_div_iff (by positivity : 1+l.t*l.t ≠ 0)]
  have a := l.low_eq
  rw [s_eq] at a
  linarith only [congrArg (fun x => l.t*x) a,congrArg (fun x => l.q*x) l.sum]

theorem low_lt : l.low < l.middle := by
  rw [middle,lt_div_iff₀' l.tpos,← sub_pos,l.left_slack]
  have := l.qpos
  have := l.tpos
  positivity

theorem middle_lt : l.middle < l.highMark := by
  rw [middle,div_lt_iff₀ l.tpos,highMark]
  have d : 1 < 2*l.t*l.t := by nlinarith only [l.tmin,sq_nonneg (l.t-17/20)]
  linarith only [mul_lt_mul_of_pos_right d l.qpos]

theorem high_le : l.highMark ≤ l.s := by
  rw [highMark,s_eq]
  linarith only [mul_le_mul_of_nonneg_right l.tmax.le l.qpos.le]

theorem middle_small : l.middle ≤ 3/17 := by
  rw [middle,div_le_iff₀ l.tpos]
  linarith only [l.qmax,l.tmin]

theorem high_small : l.highMark ≤ 3/10 := by
  rw [highMark]
  linarith only [mul_le_of_le_one_left l.qpos.le l.tmax.le,l.qmax]

theorem low_balance : l.s - l.low = l.t*l.t*l.low := by linarith only [l.low_eq]

/-- The two common terms are the costs on agreements and the
irreducible cost of the two disagreements together. -/
def line (x : ℝ) := l.a*l.s + l.b*l.q - l.tilt*x

def leftCost (flag : Bool) :=
  l.line l.low + if flag then 0 else l.b*(l.q-l.t*l.low)
def middleCost := l.line l.middle
def rightCost := l.line l.highMark + l.b*(l.t*l.highMark-l.q)

/-- The exact loss is the minimum of three affine functions of
the contamination. Only the first depends on the hit answer. -/
def loss (flag : Bool) := min (l.leftCost flag) (min l.middleCost l.rightCost)

theorem line_eq (x : ℝ) : l.line x = l.a*(l.s-x) + (l.a+l.c)*(l.t*l.t*x) + l.b*l.q := by
  unfold line tilt
  ring

theorem middle_left (f : Bool) :
    l.middleCost-l.leftCost f =
      ((if f then 0 else -(l.t*l.b))-l.tilt)*(l.middle-l.low) := by
  cases f <;> simp only [middleCost,leftCost,line,Bool.false_eq_true,↓reduceIte] <;>
    linarith only [congrArg (fun y => l.b*y) l.middle_eq]

theorem right_middle :
    l.rightCost-l.middleCost = (l.t*l.b-l.tilt)*(l.highMark-l.middle) := by
  unfold rightCost middleCost line
  linarith only [congrArg (fun y => l.b*y) l.middle_eq]

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
