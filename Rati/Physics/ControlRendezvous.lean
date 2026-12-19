/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPair
public import Rati.Physics.ControlMarkDelay

/-!
# Directed motion and synchronized arrival

For finite edit systems, coverage is exactly directed reachability
inside each invariant context. Under coverage a common-edit edge can
be retraced by a pair of words of equal length. Thus the diagonal
condition implies that any two points can be brought to the same
point in the same time, with different words allowed.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} {E : EditAction X A}

/-- Retrace a move at a known input. The return word can depend on
both the edit and the starting point. -/
theorem Covered.back [Finite X] (cover : E.Covered) (x : X) (a : A) :
    ∃ w, E.execute w (E.move x a) = x := by
  obtain ⟨b, hx⟩ := cover.mark x
  obtain ⟨w, eq⟩ := b.undo [a]
  exact ⟨w, eq x hx⟩

theorem Covered.mobile [Finite X] (cover : E.Covered) : E.Mobile := by
  intro s x y
  let can (z : X) := ∃ w, E.execute w z = y.val
  have fixed (z a) : can (E.move z a) = can z := by
    refine propext ⟨fun ⟨w, h⟩ => ⟨a :: w, h⟩, ?_⟩
    rintro ⟨w, ok⟩
    obtain ⟨v, back⟩ := cover.back z a
    exact ⟨v ++ w, by rw [execute_append, back, ok]⟩
  obtain ⟨g, rule, _⟩ := (E.invariant_iff can).mp fixed
  have eq : can y.val = can x.val := (congrFun rule _).symm.trans
    ((congrArg g (y.property.trans x.property.symm)).trans (congrFun rule _))
  obtain ⟨w, ok⟩ := (show can x.val from eq ▸ (show can y.val from ⟨[], rfl⟩))
  exact ⟨w, Subtype.ext ((E.play_val x w).trans ok)⟩

theorem covered_iff_mobile [Finite X] (E : EditAction X A) : E.Covered ↔ E.Mobile :=
  ⟨Covered.mobile, Mobile.covered⟩

/-- Bring two known states together with independently chosen words
of the same length. No common edit or wait is presupposed. -/
def Meet (E : EditAction X A) (x y : X) : Prop :=
  ∃ u v : List A, u.length = v.length ∧ E.execute u x = E.execute v y

private theorem repeat_same {x : X} {u : List A} (h : E.execute u x = x) (n : ℕ) :
    E.execute (repeatWord u n) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeatWord, execute_append, h, ih]

/-- Pad by cycles at the two points. Both complete return trips have
duration equal to the product of the two original cycle lengths. -/
theorem Covered.back_pair [Finite X] (cover : E.Covered) (x y : X) (a b : A) :
    ∃ u v : List A, u.length = v.length ∧
      E.execute u (E.move x a) = x ∧ E.execute v (E.move y b) = y := by
  obtain ⟨u, ux⟩ := cover.back x a
  obtain ⟨v, vy⟩ := cover.back y b
  refine ⟨u ++ repeatWord (a :: u) v.length, v ++ repeatWord (b :: v) u.length, ?_, ?_, ?_⟩
  · simp only [List.length_append, repeat_length, List.length_cons, Nat.mul_add,
      Nat.mul_one, Nat.mul_comm v.length u.length]
    omega
  · rw [execute_append, ux, repeat_same (u := a :: u) ux]
  · rw [execute_append, vy, repeat_same (u := b :: v) vy]

theorem meet_iff [Finite X] (cover : E.Covered) (x y : X) (a b : A) :
    E.Meet x y ↔ E.Meet (E.move x a) (E.move y b) := by
  constructor
  · rintro ⟨l, r, len, hit⟩
    obtain ⟨u, v, eq, ux, vy⟩ := cover.back_pair x y a b
    exact ⟨u ++ l, v ++ r, by simp [eq, len], by rw [execute_append, execute_append, ux, vy, hit]⟩
  · rintro ⟨l, r, len, hit⟩
    exact ⟨a :: l, b :: r, by simp [len], hit⟩

theorem Diagonal.meet [Finite X] (pairs : E.Diagonal) (cover : E.Covered) :
    ∀ x y, E.Meet x y :=
  E.diagonal_iff.mp pairs E.Meet (fun _ => ⟨[], [], rfl, rfl⟩)
    (fun x y a => meet_iff cover x y a a)

end Rati.Physics.EditAction
