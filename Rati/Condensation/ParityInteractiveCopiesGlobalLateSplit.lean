/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateAgreement

/-!
# A least favourable split between agreements
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData) (f : Bool)

/-- If the tilt is small enough, split the uncertain mass so
that the two agreements balance after silence, allowing for the
disagreement payoff left exposed by the original plan. -/
theorem allocate {r : ℝ} (p : 0 ≤ r) (u : l.tilt ≤ -r) :
    ∃ A D, l.a ≤ A ∧ l.a ≤ D ∧ A+D = 2*l.a+l.c ∧ A+r = l.t*l.t*D := by
  let D := (2*l.a+l.c+r)/(1+l.t*l.t)
  have pos : 0 < 1+l.t*l.t := by have := l.tpos; positivity
  have eq : (1+l.t*l.t)*D = 2*l.a+l.c+r := mul_div_cancel₀ _ pos.ne'
  refine ⟨2*l.a+l.c-D,D,?_,?_,by ring,by linarith only [eq]⟩
  · unfold tilt at u
    have b : D ≤ l.a+l.c := (div_le_iff₀ pos).mpr (by linarith only [u])
    linarith only [b]
  apply (le_div_iff₀ pos).mpr
  have h := mul_le_of_le_one_left l.tpos.le l.tmax.le
  linarith only [mul_le_of_le_one_right l.a0 (h.trans l.tmax.le),p,l.c0]

theorem left_stake (p : l.tilt ≤ if f then 0 else -(l.t * l.b)) :
    ∃ z, l.Ready f z ∧ l.prize z = l.leftCost f := by
  let y := if f then l.b else 0
  have a : y ∈ Icc 0 l.b := by unfold y; split; exacts [⟨l.b0,le_rfl⟩,⟨le_rfl,l.b0⟩]
  have e : (if f then 0 else -(l.t*l.b)) = -(l.t*(l.b-y)) := by
    cases f <;> simp [y]
  rw [e] at p
  obtain ⟨A,D,x,d,g,h⟩ := l.allocate (mul_nonneg l.tpos.le (sub_nonneg.mpr a.2)) p
  refine ⟨⟨A,D,A,0,y⟩,⟨x,d,g,⟨l.a0.trans x,le_rfl⟩,⟨le_rfl,l.b0⟩,a,fun v => ite_eq_left v,
    ?_,le_add_of_nonneg_right (mul_nonneg l.tpos.le l.b0)⟩,?_⟩
  · dsimp only; linarith only [h]
  have m : l.s*A = l.low*(l.t*l.t*(2*l.a+l.c)-l.t*(l.b-y)) := by
    rw [← g,← l.low_eq]
    linarith only [congrArg (fun w => l.low*w) h]
  have k : (if f then 0 else l.b*(l.q-l.t*l.low)) = (l.b-y)*(l.q-l.t*l.low) := by
    cases f <;> simp [y]
  have v : 2*l.t*l.q + l.q^2 = l.s := by unfold s t; ring
  rw [leftCost,l.line_eq,k,l.low_balance]
  dsimp only [prize]
  linarith only [m,congrArg (fun w => w*A) v]

theorem stake : ∃ z, l.Ready f z ∧ l.prize z = l.loss f := by
  rcases le_total l.tilt (if f then 0 else -(l.t*l.b)) with h|h
  · rw [l.left_best h]
    exact l.left_stake f h
  rcases le_total l.tilt (l.t*l.b) with d|d
  · rw [l.middle_best h d]
    exact l.middle_stake f h d
  rw [l.right_best f d]
  exact l.right_stake f d

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
