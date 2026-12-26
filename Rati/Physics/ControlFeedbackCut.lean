/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkDelay
public import Rati.Physics.ControlFeedbackBranch
public import Rati.Physics.ControlFactors

/-!
# From binary decisions to cuts on physical states

Index membership in a strongest guarantee by individual possible
states. If feedback never gains by branching once, two states left
possible together with different readings have futures in different
independent blocks, at every common time.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open ControlFactors

variable {X O A : Type} (E : EditAction X A)

/-- Sets of possible states, viewed as membership patterns indexed by
physical states. A cut here splices the two sets along that subset of X. -/
def patterns : Set (X → Prop) := {D | E.MinimalImage (Set.ofPred D)}

/-- Independent words of equal duration can send the pair into a single
block of the membership patterns. They need not reach the same point. -/
def CanLink (x y : X) : Prop :=
  ∃ u v : List A, u.length = v.length ∧ E.execute v y ∈ block E.patterns (E.execute u x)

variable {E} {sense : X → O}

theorem Meet.canLink {x y : X} (h : E.Meet x y) : E.CanLink x y := by
  obtain ⟨u, v, len, hit⟩ := h
  exact ⟨u, v, len, hit ▸ (blocks E.patterns).refl _⟩

private theorem splice_choice (b : E.Mark) {o : O} {l r : List A} {C : Set X}
    (left : ∀ x ∈ b.val, E.execute l x ∈ C ↔ sense x = o)
    (right : ∀ x ∈ b.val, E.execute r x ∈ C ↔ sense x = o) :
    E.chooseWord sense o l r '' b.val =
      Set.ofPred (splice (V := fun _ => Prop) C (· ∈ E.execute l '' b.val)
        (· ∈ E.execute r '' b.val)) := by
  ext z
  simp only [Set.mem_ofPred_eq]
  by_cases hz : z ∈ C
  · rw [splice_inside hz]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases eq : sense x = o
      · exact ⟨x, hx, by simp [chooseWord, eq]⟩
      · rw [chooseWord, ite_eq_right eq] at hz
        exact (eq ((right x hx).mp hz)).elim
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp [chooseWord, (left x hx).mp hz]⟩
  · rw [splice_outside hz]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases eq : sense x = o
      · rw [chooseWord, ite_eq_left eq] at hz
        exact (hz ((left x hx).mpr eq)).elim
      · exact ⟨x, hx, by simp [chooseWord, eq]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by simp [chooseWord, mt (right x hx).mpr hz]⟩

variable [Finite X]

/-- If a binary choice never helps, then after any specified duration
the original observation cell is recoverable by a cut of the possible
output sets. The cell need only be recovered on this mark's futures. -/
theorem NoBranchGain.cut (h : E.NoBranchGain sense) (b : E.Mark) (o : O) (t : List A) :
    ∃ C, Cut E.patterns C ∧ ∀ x ∈ b.val, ∀ w : List A, w.length = t.length →
      (E.execute w x ∈ C ↔ sense x = o) := by
  obtain ⟨pad, fixed, ready⟩ := b.deadline
  let m := (pad ++ t).length
  let C : Set X := {z | ∃ x ∈ b.val, sense x = o ∧
    ∃ w : List A, w.length = m ∧ E.execute w x = z}
  have recovers (w : List A) (len : w.length = m) (x) (hx : x ∈ b.val) :
      E.execute w x ∈ C ↔ sense x = o := by
    refine ⟨?_, fun eq => ⟨x, hx, eq, w, len, rfl⟩⟩
    rintro ⟨y, hy, eq, v, l, hit⟩
    exact ((E.sameRank_iff sense).mp h.sameRank x y ⟨_, b.property, hx, hy⟩
      ⟨w, v, len.trans l.symm, hit.symm⟩).trans eq
  refine ⟨C, ?_, fun x hx w len => ?_⟩
  · intro a ha e he
    obtain ⟨l, ll, el⟩ := ready t ⟨Set.ofPred a, ha⟩
    obtain ⟨r, lr, er⟩ := ready t ⟨Set.ofPred e, he⟩
    change E.execute l '' b.val = Set.ofPred a at el
    change E.execute r '' b.val = Set.ofPred e at er
    have good := (b.can_image _ (h b o l r (ll.trans lr.symm))).1
    rw [splice_choice b (recovers l ll) (recovers r lr), el, er] at good
    exact good
  · have hc := recovers (pad ++ w) (by simp [m, len]) x hx
    rwa [execute_append, fixed x hx] at hc

theorem NoBranchGain.equal (h : E.NoBranchGain sense) :
    ∀ x y, E.together x y → E.CanLink x y → sense x = sense y := by
  rintro x y ⟨D, best, hx, hy⟩ ⟨u, v, len, linked⟩
  obtain ⟨C, cut, ok⟩ := h.cut ⟨D, best⟩ (sense x) u
  exact ((ok y hy v len.symm).mp ((cut.together linked).mp ((ok x hx u rfl).mpr rfl))).symm

end Rati.Physics.EditAction
