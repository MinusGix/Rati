/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateFlag

/-!
# A strictly better overlap on the exposed row
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData) {k : Mode}

def matched (i j : Quad) :=
  (if j = base then l.t else 0) + (if j = i.swap then l.q-l.t*l.low/2 else 0)

theorem matched_mass (i : Quad) : 1 - ∑ j, l.matched i j = l.t*l.low/2 := by
  simp [matched,Finset.sum_add_distrib]
  linarith only [l.sum]

theorem matched_target (v : Repeats l.n k) (o j : Bool) (a : Quad) :
    l.matched (exposed o j) a ≤ table l.q (agree l.q k) (differ l.q k) (exposed o j) a := by
  have d := (l.limits v).2
  have p := l.qpos
  have t := l.tpos
  have u : l.q-l.t*l.low/2 ≤ l.q := sub_le_self _ (by have := l.low_pos; positivity)
  have r : l.q-l.t*l.low/2 ≤ l.q*(1-differ l.q k) := by
    have c : 2*differ l.q k ≤ l.t := by linarith only [d.2,l.qmax,l.tmin]
    linarith only [mul_le_mul_of_nonneg_left c p.le,mul_le_mul_of_nonneg_left l.q_low t.le]
  unfold exposed
  obtain ⟨x,y⟩ := a
  split <;> cases x <;> cases y <;>
    simp only [matched,base,table,four,Prod.swap,Prod.mk.injEq,add_zero,zero_add,
      Bool.false_eq_true,Bool.true_eq_false,true_and,and_true,false_and,↓reduceIte] <;>
    first | exact le_rfl | exact u | exact r | exact mul_nonneg p.le d.1

def betterError (o j : Bool) (i : Quad) :=
  if i = exposed o j then l.t*l.low/2 else (l.symmetric l.low 0).errors l.q i

theorem better_cap (o j : Bool) (i : Quad) : l.betterError o j i ≤ l.t*l.t*l.low := by
  unfold betterError
  split
  · have v : 1/2 ≤ l.t := by linarith only [l.tmin]
    linarith only [mul_le_mul_of_nonneg_right v (mul_pos l.tpos l.low_pos).le]
  exact l.error_cap le_rfl (.inl rfl) i

theorem better_sum (o j : Bool) :
    let f := l.betterError o j
    l.a*(f (false,false)+f (true,true)) + l.b*(f (false,true)+f (true,false)) +
      l.c*(l.t*l.t*l.low) = l.leftCost true := by
  simp only [betterError,l.errors,exposed,leftCost,↓reduceIte,l.line_eq]
  split <;> simp [four] <;> ring

theorem low_fit (v : Repeats l.n k) :
    (l.symmetric l.low 0).Fits l.q (agree l.q k) (differ l.q k) := by
  have t := mul_le_mul_of_nonneg_left l.low_lt.le l.tpos.le
  rw [l.middle_eq] at t
  exact l.fit (l.limits v).1 (l.limits v).2 ⟨le_rfl,(l.low_lt.trans l.middle_lt).le⟩
    le_rfl (sub_nonpos.mpr t)

theorem improved_le (v : Repeats l.n k) {K : Channel Quad Quad ℝ} {x : Quad} (o j : Bool)
    (z : K x base = l.t) (w : K x (true, true) = l.q ^ 2) (y : Quad) :
    l.matched (exposed o j) y ≤
      (l.improved (l.low_fit v).draw (exposed o j)).comp K x y := by
  rw [l.redistribute z w]
  have p := l.tpos
  have a : (l.low_fit v).draw base = 1-l.low := by
    change 1-(l.symmetric l.low 0).mass = _
    rw [symmetric_mass]
  by_cases b : y = base
  · subst y
    have d : base ≠ (exposed o j).swap := by unfold exposed; split <;> decide
    rw [a,matched,residual,ite_eq_right d,ite_eq_right d,ite_eq_left rfl,ite_eq_left rfl]
    linarith only [l.sum]
  by_cases m : y = (exposed o j).swap
  · rw [matched,ite_eq_right b,ite_eq_right b,ite_eq_left m,ite_eq_left m]
    have e : (l.low_fit v).draw y = l.low/2 := by
      rw [m]
      unfold exposed
      split <;> rfl
    rw [e,residual]
    linarith
  simp [matched,m,b,mul_nonneg p.le ((l.low_fit v).draw.nonneg y)]

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
