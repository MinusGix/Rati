/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateStakes

/-!
# Keeping all the uncertain mass on the second agreement
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData) (f : Bool)

theorem right_stake (h : l.t * l.b ≤ l.tilt) :
    ∃ z, l.Ready f z ∧ l.prize z = l.rightCost := by
  let u := l.t*l.t*(l.a+l.c) + l.t * l.b
  have x : 0 ≤ u := add_nonneg
    (mul_nonneg (mul_nonneg l.tpos.le l.tpos.le) (add_nonneg l.a0 l.c0))
    (mul_nonneg l.tpos.le l.b0)
  refine ⟨⟨l.a,l.a+l.c,u,l.b,l.b⟩,⟨le_rfl,le_add_of_nonneg_right l.c0,by dsimp; ring,
    ⟨x,?_⟩,⟨l.b0,le_rfl⟩,⟨l.b0,le_rfl⟩,fun _ => rfl,?_,?_⟩,?_⟩
  · change u ≤ l.a
    unfold u
    unfold tilt at h
    linarith only [h]
  · dsimp only [u]; ring
  · have v := l.tilt_le
    unfold tilt at v
    dsimp only [u]
    linarith only [v]
  rw [rightCost,l.line_eq]
  dsimp only [prize,u,highMark,s,t]
  ring

theorem split_stake (p : (if f then 0 else -(l.t * l.b)) ≤ l.tilt)
    (h : l.tilt ≤ l.t * l.b) :
    ∃ x ∈ Icc 0 l.b, ∃ y ∈ Icc 0 l.b, (f = true → y = l.b) ∧
      l.t*(x+y) = l.tilt+l.t * l.b := by
  have d : l.t*(l.tilt/l.t) = l.tilt := mul_div_cancel₀ _ l.tpos.ne'
  rcases le_total 0 l.tilt with g|g
  · exact ⟨l.tilt/l.t,⟨div_nonneg g l.tpos.le,(div_le_iff₀' l.tpos).mpr h⟩,
      l.b,⟨l.b0,le_rfl⟩,fun _ => rfl,by rw [mul_add,d]⟩
  refine ⟨0,⟨le_rfl,l.b0⟩,l.b+l.tilt/l.t,⟨?_,?_⟩,?_,?_⟩
  · apply nonneg_of_mul_nonneg_right _ l.tpos
    rw [mul_add,d]
    split at p <;> linarith only [p,mul_nonneg l.tpos.le l.b0]
  · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg g l.tpos.le)
  · intro e
    rw [ite_eq_left e] at p
    simp [le_antisymm g p]
  rw [zero_add,mul_add,d,add_comm]

theorem middle_stake (p : (if f then 0 else -(l.t * l.b)) ≤ l.tilt)
    (h : l.tilt ≤ l.t * l.b) : ∃ z, l.Ready f z ∧ l.prize z = l.middleCost := by
  obtain ⟨x,a,y,b,g,r⟩ := l.split_stake f p h
  refine ⟨⟨l.a,l.a+l.c,l.a,x,y⟩,⟨le_rfl,le_add_of_nonneg_right l.c0,by dsimp; ring,
    ⟨l.a0,le_rfl⟩,a,b,g,?_,le_add_of_nonneg_right (mul_nonneg l.tpos.le l.b0)⟩,?_⟩
  · dsimp only
    rw [r,tilt]
    ring
  have v : 2*l.t*l.q + l.q^2 = l.s := by unfold s t; ring
  dsimp only [prize,middleCost,line]
  linarith only [congrArg (fun w => w*l.a) v,congrArg (fun w => w*l.middle) r,
    congrArg (fun w => w*(x+y-l.b)) l.middle_eq]

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
