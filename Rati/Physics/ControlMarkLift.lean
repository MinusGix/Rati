/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkProduct

/-!
# Lifting and descending control splits

Every physical split has a unique extension to the marked system.
On the covered part, going back to physical states is exactly a test
that the new physical point is independent of the two input marks.
The split induced on the marks has a direct test on their members.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X Y A : Type} {E : EditAction X A} {P : EditAction Y A}
  {project : Y → X} {d : X → X → X}

/-- An onto map of edit systems transports a split if the replacement
has a well-defined result in the target. -/
theorem Presents.descend (h : E.Presents P project) (all : Function.Surjective project)
    {pick : Y → Y → Y} (p : P.actions.Split pick)
    (eq : ∀ x y, project (pick x y) = d (project x) (project y)) : E.actions.Split d := by
  refine ⟨?_, ?_, ?_, fun u v => ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := all x
    rw [← eq, p.diag]
  · intro x y z w
    obtain ⟨a, rfl⟩ := all x
    obtain ⟨b, rfl⟩ := all y
    obtain ⟨c, rfl⟩ := all z
    obtain ⟨e, rfl⟩ := all w
    rw [← eq, ← eq, ← eq, p.rect, eq]
  · intro u _ x y
    obtain ⟨a, rfl⟩ := all x
    obtain ⟨b, rfl⟩ := all y
    change E.execute u _ = d (E.execute u _) (E.execute u _)
    rw [← eq, ← h.execute, ← h.execute, ← h.execute, ← eq]
    exact congrArg project (p.preserve u () a b)
  · obtain ⟨w, ok⟩ := p.merge u v
    refine ⟨w, fun _ x => ?_⟩
    obtain ⟨a, rfl⟩ := all x
    change E.execute w _ = d (E.execute u _) (E.execute v _)
    rw [← h.execute, ← h.execute, ← h.execute, ← eq]
    exact congrArg project (ok () a)

variable [Finite X] (h : E.actions.Split d)

include h

/-- An inclusion suffices to recognize any proposed induced split.
The two sets in question are both minimum images. -/
theorem combineMarks_iff (c : E.Mark → E.Mark → E.Mark) :
    combineMarks h = c ↔
      ∀ a b : E.Mark, ∀ x ∈ a.val, ∀ y ∈ b.val, d x y ∈ (c a b).val := by
  constructor
  · rintro rfl a b x hx y hy
    exact ⟨x, hx, y, hy, rfl⟩
  · intro ok
    refine funext fun a => funext fun b => Subtype.ext ?_
    have sub : (combineMarks h a b).val ⊆ (c a b).val := Set.image2_subset_iff.mpr (ok a b)
    exact Set.Subset.antisymm sub ((c a b).property.2 _ sub (mixed_minimal h a b).1)

/-- Mix the records and the physical states together. -/
def combineMarked (x y : E.Marked) : E.Marked :=
  ⟨combineMarks h x.mark y.mark, d x.state y.state, x.state, x.mem, y.state, y.mem, rfl⟩

theorem marked_mix {k u v} (m : E.Mixes d k u v) :
    E.marked.Mixes (combineMarked h) k u v := by
  intro x y
  refine Marked.ext (Subtype.ext ?_) ?_
  · change (E.marked.execute k _).mark.val =
      Set.image2 d (E.marked.execute u x).mark.val (E.marked.execute v y).mark.val
    rw [marked_exec, marked_exec, marked_exec]
    change E.execute k '' Set.image2 d x.mark.val y.mark.val = _
    rw [Set.image_image2, Set.image2_image_left, Set.image2_image_right]
    exact congrArg (fun f => Set.image2 f x.mark.val y.mark.val) (funext fun a => funext (m a))
  · change (E.marked.execute k _).state =
      d (E.marked.execute u x).state (E.marked.execute v y).state
    rw [E.marked_presents.execute, E.marked_presents.execute, E.marked_presents.execute]
    exact m _ _

variable [Nonempty X]

theorem split_marked : E.marked.actions.Split (combineMarked h) := by
  have diag (p : E.Marked) : combineMarked h p p = p :=
    Marked.ext ((split_marks h).diag _) (h.diag _)
  refine ⟨diag, fun _ _ _ _ => Marked.ext ((split_marks h).rect ..) (h.rect ..),
    fun w _ => marked_mix h (k := w) (u := w) (v := w) (h.preserve w ()), fun u v => ?_⟩
  obtain ⟨k, mix⟩ := mixes h u v
  exact ⟨k, fun _ b => (congrArg (E.marked.execute k) (diag b).symm).trans
    (marked_mix h mix b b)⟩

/-- A commuting split on the marked system has no freedom left in
its first coordinate once the physical replacement is specified. -/
theorem marked_unique {g : E.Marked → E.Marked → E.Marked} (p : E.marked.actions.Split g)
    (over : ∀ x y, (g x y).state = d x.state y.state) : g = combineMarked h := by
  have ne : Nonempty E.Marked := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨_, hit⟩ := E.marked_presents.enters
    obtain ⟨y, _⟩ := hit x
    exact ⟨y⟩
  funext x y
  refine Marked.ext (Subtype.ext ?_) (over x y)
  let cell (m : E.Mark) : E.marked.Mark := ⟨_, E.mark_writable.minimal m⟩
  have best := mixed_minimal p (cell x.mark) (cell y.mark)
  obtain ⟨b, _, whole⟩ := E.mark_writable.captures.fiber best
  have same (s t : E.Marked) (l : s.mark = x.mark) (r : t.mark = y.mark) :
      (g s t).mark = b := by
    change g s t ∈ {z | z.mark = b}
    rw [← whole]
    exact ⟨s, l, t, r, rfl⟩
  have sub : (combineMarked h x y).mark.val ⊆ (g x y).mark.val := by
    rintro _ ⟨s, hs, t, ht, rfl⟩
    let a : E.Marked := ⟨x.mark, s, hs⟩
    let c : E.Marked := ⟨y.mark, t, ht⟩
    change d a.state c.state ∈ _
    rw [← over, same x y rfl rfl, ← same a c rfl rfl]
    exact (g a c).mem
  exact Set.Subset.antisymm ((g x y).mark.property.2 _ sub
    (combineMarked h x y).mark.property.1) sub

omit h in
/-- When all points are covered, the exact obstruction to descent
is dependence on a mark beyond the associated physical state. -/
theorem descends_iff (all : E.Covered) {g : E.Marked → E.Marked → E.Marked}
    (p : E.marked.actions.Split g) :
    (∃ d, ∃ h : E.actions.Split d, g = combineMarked h) ↔
      ∀ x y z w, x.state = z.state → y.state = w.state → (g x y).state = (g z w).state := by
  constructor
  · rintro ⟨d, _, rfl⟩ x y z w l r
    exact congrArg₂ d l r
  · intro same
    have onto := E.marked_surjective_iff.mpr all
    choose pick hit using fun x => onto x
    let d (x y) := (g (pick x) (pick y)).state
    have eq (x y) : (g x y).state = d x.state y.state :=
      same _ _ _ _ (hit _).symm (hit _).symm
    have h := E.marked_presents.descend onto p eq
    exact ⟨_, h, marked_unique h p eq⟩

/-- Where two words agree even on the residual data. -/
def agreement (E : EditAction X A) (u v : List A) : Set E.Mark :=
  {B | ∀ x ∈ B.val, E.execute u x = E.execute v x}

omit [Nonempty X] in
/-- Every physical split must respect each such agreement relation.
This can rule out lifting a guarantee split even with disjoint marks. -/
theorem agreement_closed (u v : List A) {a b : E.Mark}
    (left : a ∈ E.agreement u v) (right : b ∈ E.agreement u v) :
    combineMarks h a b ∈ E.agreement u v := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have preserve (w) : E.execute w (d x y) = d (E.execute w x) (E.execute w y) :=
    h.preserve w () x y
  rw [preserve, preserve, left x hx, right y hy]

omit [Nonempty X] in
/-- Overlap is a second relation that must be preserved. -/
theorem overlap_closed {a b c e : E.Mark}
    (left : (a.val ∩ b.val).Nonempty) (right : (c.val ∩ e.val).Nonempty) :
    ((combineMarks h a c).val ∩ (combineMarks h b e).val).Nonempty := by
  obtain ⟨x, hx, hx'⟩ := left
  obtain ⟨y, hy, hy'⟩ := right
  exact ⟨d x y, ⟨x, hx, y, hy, rfl⟩, ⟨x, hx', y, hy', rfl⟩⟩

end Rati.Physics.EditAction
