/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateUpper

/-!
# Four-action decisions that reward an opposite pair of marks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData

/-- A and D are the two agreement weights. The two single marks
each earn U on the first agreement, and silence earns x and y
on the two disagreements. -/
structure Stake where
  A : ℝ
  D : ℝ
  U : ℝ
  x : ℝ
  y : ℝ

variable (l : LawData)

def pay (z : Stake) : Reward :=
  four (four 0 z.U z.U z.A)
    (four z.x 0 l.b 0)
    (four z.y l.b 0 0)
    (four z.D 0 0 0)

/-- Constraints on a task for which the opposite plan has no
reason to depart from the constant action. -/
structure Ready (f : Bool) (z : Stake) : Prop where
  first : l.a ≤ z.A
  last : l.a ≤ z.D
  total : z.A+z.D = 2*l.a+l.c
  unit : z.U ∈ Icc 0 z.A
  B : z.x ∈ Icc 0 l.b
  C : z.y ∈ Icc 0 l.b
  exposed : f = true → z.y = l.b
  tight : z.U + l.t*l.b = l.t*(z.x+z.y)+l.t*l.t*z.D
  cap : z.A ≤ z.U+l.t*l.b

def prize (z : Stake) :=
  2*l.t*l.q*z.U + l.q^2*z.A + l.q*(2*l.b-z.x-z.y)

theorem prize_eq (z : Stake) : advantage l.q l.q 0 (l.pay z) = l.prize z := by
  simp only [advantage,sum_four,table,four,pay,base,prize,t]
  ring

variable {l} {z : Stake} {f : Bool} (h : l.Ready f z)

include h

theorem Ready.test (u o : Bool) : reward u o (l.pay z) ∈ Channel.tests l.weights := by
  obtain ⟨w,b,k⟩ := l.assign u o h.first h.last h.total
  refine ⟨w,b,fun i j => ?_⟩
  have d := k (state u o i)
  rw [involution] at d
  rw [d,reward]
  obtain ⟨x,y⟩ := state u o i
  obtain ⟨c,r⟩ := j
  cases x <;> cases y <;> cases c <;> cases r <;>
    simp only [pay,four,mem_Icc] <;>
    constructor <;> linarith only [l.a0,l.b0,h.last,h.unit.1,h.unit.2,h.B.1,h.B.2,h.C.1,h.C.2]

theorem Ready.stable : Stable l.q f (l.pay z) := by
  have d := l.a0.trans h.last
  have b := l.safe.trans (mul_le_mul_of_nonneg_left h.last l.tpos.le)
  have e : l.b ≤ z.y + (if f then 0 else l.t)*z.D := by
    split
    · rename_i v
      rw [h.exposed v,zero_mul,add_zero]
    exact b.trans (le_add_of_nonneg_left h.C.1)
  have g := mul_nonneg l.tpos.le l.b0
  rintro ⟨x,y⟩
  cases x <;> cases y <;>
    simp only [show 1-l.q = l.t from rfl,pay,four] <;>
    refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [d,b,e,g,l.b0,h.B.1,h.tight,h.cap]

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
