/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlEditSplit

/-!
# Strongest guarantees always have a canonical control product

Allow arbitrary finite words, with no deadline. Even if the original
physical state has conflicting decompositions, the action on its minimum
images has a unique finest product accounting for all its splits. Each
physical split induces a valid split there, given by mixing the two sets
of physical possibilities. This works even if these sets overlap.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A : Type} (E : EditAction X A) [Finite X]

/-- What each word does to the strongest attainable guarantees. -/
def onMarks : EditAction E.Mark A := ⟨E.nextMark⟩

theorem onMarks_exec (w : List A) (b : E.Mark) :
    (E.onMarks.execute w b).val = E.execute w '' b.val := by
  induction w generalizing b with
  | nil => exact (Set.image_id _).symm
  | cons a w ih => exact (ih (E.nextMark b a)).trans (Set.image_image ..)

/-- A word reaching a minimum image from the whole space is a constant
operation on marks. -/
theorem write_mark (d : E.Mark) : ∃ w, ∀ b, E.onMarks.execute w b = d := by
  obtain ⟨w, hit⟩ := d.property.realized
  refine ⟨w, fun b => Subtype.ext ?_⟩
  obtain ⟨u, eq⟩ := b.property.realized
  rw [onMarks_exec, ← eq, ← image_append, d.property.after hit]

theorem mark_nonempty : Nonempty E.Mark := by
  obtain ⟨w, best⟩ := E.exists_minimum
  exact ⟨⟨_, (E.minimal_iff_minimum _).mpr ⟨w, best, rfl⟩⟩⟩

theorem marks_compatible : E.onMarks.actions.Compatible := by
  obtain ⟨d⟩ := E.mark_nonempty
  obtain ⟨w, ok⟩ := E.write_mark d
  exact E.onMarks.actions_compatible ⟨w, fun x y => (ok x).trans (ok y).symm⟩

/-- The factors in any such product are uniquely matched to the
intrinsic ones by ControlFamily.ProductView.uniqueFactors. -/
theorem marks_product : E.onMarks.actions.HasProduct := by
  let _ := E.mark_nonempty
  exact E.onMarks.actions.finite_product_iff.mpr E.marks_compatible

variable {E} {d : X → X → X} (h : E.actions.Split d)

include h

omit [Finite X] in
/-- Every individual guarantee is rectangular in any physical split. -/
theorem mark_diag (b : E.Mark) : Set.image2 d b.val b.val = b.val := by
  obtain ⟨w, hit⟩ := b.property.realized
  refine Set.Subset.antisymm (Set.image2_subset_iff.mpr ?_) (fun x hx => ⟨x, hx, x, hx, h.diag x⟩)
  intro x hx y hy
  rw [← hit] at hx hy ⊢
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  exact ⟨d s t, h.preserve w () s t⟩

omit [Finite X] in
/-- A mixed word sends a rectangular mark to the product of the two
component images of that same mark. -/
theorem mixed_image {k u v} (m : E.Mixes d k u v) (b : E.Mark) :
    E.execute k '' b.val = Set.image2 d (E.execute u '' b.val) (E.execute v '' b.val) := by
  conv_lhs => rw [← mark_diag h b, Set.image_image2]
  rw [Set.image2_image_left, Set.image2_image_right]
  exact congrArg (fun f => Set.image2 f b.val b.val) (funext fun x => funext (m x))

theorem mixed_minimal (a b : E.Mark) : E.MinimalImage (Set.image2 d a.val b.val) := by
  obtain ⟨u, left⟩ := E.write_mark a
  obtain ⟨v, right⟩ := E.write_mark b
  obtain ⟨k, mix⟩ := mixes h u v
  have same := mixed_image h mix a
  rw [← E.onMarks_exec, ← E.onMarks_exec, ← E.onMarks_exec, left, right] at same
  exact same ▸ (E.onMarks.execute k a).property

/-- The induced replacement acts on whole sets of residual possibilities. -/
def combineMarks (a b : E.Mark) : E.Mark :=
  ⟨Set.image2 d a.val b.val, mixed_minimal h a b⟩

theorem mark_mix {k u v} (m : E.Mixes d k u v) :
    E.onMarks.Mixes (combineMarks h) k u v := by
  intro a b
  apply Subtype.ext
  change (E.onMarks.execute k _).val =
    Set.image2 d (E.onMarks.execute u a).val (E.onMarks.execute v b).val
  rw [onMarks_exec, onMarks_exec, onMarks_exec]
  change E.execute k '' Set.image2 d a.val b.val = _
  rw [Set.image_image2, Set.image2_image_left, Set.image2_image_right]
  exact congrArg (fun f => Set.image2 f a.val b.val) (funext fun x => funext (m x))

variable [Nonempty X]

/-- The same operational test, now on the strongest guarantees. -/
theorem split_marks : E.onMarks.actions.Split (combineMarks h) := by
  refine ⟨fun b => Subtype.ext (mark_diag h b), ?_,
    fun w _ => mark_mix h (k := w) (u := w) (v := w) (h.preserve w ()), fun u v => ?_⟩
  · intro a b c e
    apply Subtype.ext
    change Set.image2 d (Set.image2 d a.val b.val) (Set.image2 d c.val e.val) =
      Set.image2 d a.val e.val
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, y, _, rfl⟩, _, ⟨z, _, t, ht, rfl⟩, rfl⟩
      exact ⟨x, hx, t, ht, (h.rect ..).symm⟩
    · obtain ⟨s⟩ := ‹Nonempty X›
      obtain ⟨u, hit⟩ := b.property.1
      obtain ⟨v, hit'⟩ := c.property.1
      rintro _ ⟨x, hx, t, ht, rfl⟩
      exact ⟨_, ⟨x, hx, _, hit s, rfl⟩, _, ⟨_, hit' s, t, ht, rfl⟩, h.rect ..⟩
  · obtain ⟨k, mix⟩ := mixes h u v
    exact ⟨k, fun _ b => (congrArg (E.onMarks.execute k) (Subtype.ext (mark_diag h b)).symm).trans
      (mark_mix h mix b b)⟩

/-- Incompatibility of two physical splits cannot survive at the level
of the action on minimum images. -/
theorem marks_interchange {e : X → X → X} (g : E.actions.Split e) :
    ControlFamily.Interchange (combineMarks h) (combineMarks g) :=
  E.marks_compatible _ (split_marks h) _ (split_marks g)

end Rati.Physics.EditAction
