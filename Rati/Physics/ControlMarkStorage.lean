/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkedUniversal

/-!
# The memory needed to distinguish overlapping guarantees

A presentation is stored using the physical state and an auxiliary value.
It is allowed to omit unreachable combinations. With access to the whole
state the exact capacity needed is the largest number of distinct minimum
images through a point. A self-contained, resettable memory also has to
distinguish intersecting minimum images without looking at that point.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X Y A U V : Type} (E : EditAction X A)

/-- What a single physical state could have been prepared as. -/
abbrev MarksAt (x : X) := {d : E.Mark // x ∈ d.val}

/-- The auxiliary memory can be updated with access to the physical state. -/
def WithStorage (U : Type) : Prop :=
  ∃ (Y V : Type) (P : EditAction Y A) (project : Y → X) (read : Y → V) (tag : Y → U),
    E.Presents P project ∧ P.WritablePart read ∧
      Function.Injective (fun y => (project y, tag y))

/-- The stronger requirement that the extra memory can itself be
reset and updated from its previous value and the edit alone. -/
def BlindStorage (U : Type) : Prop :=
  ∃ (Y V : Type) (P : EditAction Y A) (project : Y → X) (read : Y → V) (tag : Y → U),
    E.Presents P project ∧ P.WritablePart read ∧
      Function.Injective (fun y => (project y, tag y)) ∧ P.Resettable tag

variable {E} {P : EditAction Y A} {project : Y → X}

theorem Presents.nonempty [Nonempty X] (h : E.Presents P project) : Nonempty Y := by
  obtain ⟨w, ok⟩ := h.enters
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, _⟩ := ok x
  exact ⟨y⟩

theorem BlindStorage.forget (ok : E.BlindStorage U) : E.WithStorage U := by
  obtain ⟨_, _, _, _, _, _, h, p, inj, _⟩ := ok
  exact ⟨_, _, _, _, _, _, h, p, inj⟩

variable (E) [Finite X] [Nonempty X]

/-- No alternative implementation can reduce this capacity requirement.
Conversely, a different encoding at each physical state suffices. -/
theorem withStorage_iff (U : Type) :
    E.WithStorage U ↔ ∀ x, Nonempty (E.MarksAt x ↪ U) := by
  constructor
  · rintro ⟨Y, V, P, project, read, tag, h, p, inj⟩ x
    let _ := h.nonempty
    let point (d : E.MarksAt x) : E.Marked := ⟨d.val, x, d.property⟩
    choose y hit using fun d => h.lift_onto p (point d)
    have atX (d) : project (y d) = x := congrArg Marked.state (hit d)
    refine ⟨⟨fun d => tag (y d), fun a b eq => ?_⟩⟩
    have same := inj (a₁ := y a) (a₂ := y b) (Prod.ext ((atX a).trans (atX b).symm) eq)
    exact Subtype.ext (congrArg Marked.mark
      ((hit a).symm.trans ((congrArg (h.lift p) same).trans (hit b))))
  · intro fits
    let enc (x) := Classical.choice (fits x)
    let tag (p : E.Marked) := enc p.state ⟨p.mark, p.mem⟩
    refine ⟨_, _, _, _, _, tag, E.marked_presents, E.mark_writable, ?_⟩
    rintro ⟨d, x, hx⟩ ⟨b, y, hy⟩ eq
    obtain rfl : x = y := congrArg Prod.fst eq
    have same : enc x ⟨d, hx⟩ = enc x ⟨b, hy⟩ := congrArg Prod.snd eq
    exact Marked.ext (congrArg Subtype.val ((enc x).injective same)) rfl

/-- A self-contained register supplies a coloring of the intersection
graph of minimum images. This condition need not guarantee a valid
update rule. -/
theorem blind_coloring (ok : E.BlindStorage U) :
    ∃ color : E.Mark → U, ∀ d b, color d = color b →
      ∀ x, x ∈ d.val → x ∈ b.val → d = b := by
  obtain ⟨Y, V, P, project, read, tag, h, p, inj, mem⟩ := ok
  let _ := h.nonempty
  obtain ⟨f, decode, _⟩ := mem.factors
  have same (x y) (eq : read x = read y) : tag x = tag y :=
    (congrFun decode x).symm.trans
      ((congrArg f ((p.same_code _ _).mp eq)).trans (congrFun decode y))
  have chooseCell (d : E.Mark) : ∃ y, (h.lift p y).mark = d := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨w, inside⟩ := d.property.1
    obtain ⟨y, eq⟩ := h.lift_onto p ⟨d, _, inside x⟩
    exact ⟨y, congrArg Marked.mark eq⟩
  choose y desired using chooseCell
  refine ⟨fun d => tag (y d), fun d b he x hx hy => ?_⟩
  rw [← desired d] at hx
  rw [← desired b] at hy
  obtain ⟨s, hs, left⟩ := hx
  obtain ⟨t, ht, right⟩ := hy
  have eq := inj (a₁ := s) (a₂ := t) (Prod.ext (left.trans right.symm)
    ((same s _ hs).trans (he.trans (same t _ ht).symm)))
  have e : read (y d) = read (y b) := Eq.trans (Eq.symm hs) ((congrArg read eq).trans ht)
  rw [← desired d, ← desired b]
  exact Subtype.ext (congrArg (fun v => project '' {z | read z = v}) e)

/-- Remembering the whole strongest guarantee always suffices. -/
theorem blind_of_embedding (e : E.Mark ↪ U) : E.BlindStorage U := by
  let tag (q : E.Marked) := e q.mark
  refine ⟨_, _, _, _, _, tag, E.marked_presents, E.mark_writable, fun _ _ eq =>
    Marked.ext (e.injective (congrArg Prod.snd eq)) (congrArg Prod.fst eq), ?_⟩
  have stable : E.marked.Stable tag := fun _ _ eq a =>
    congrArg e (E.mark_writable.stable _ _ (e.injective eq) a)
  obtain ⟨z⟩ := E.marked_presents.nonempty
  obtain ⟨w, ok⟩ := E.mark_writable.write z.mark
  exact ⟨stable, w, fun x y => congrArg e ((ok x).trans (ok y).symm)⟩

theorem blind_iff_of_intersecting (all : ∀ d b : E.Mark, (d.val ∩ b.val).Nonempty)
    (U : Type) : E.BlindStorage U ↔ Nonempty (E.Mark ↪ U) := by
  refine ⟨fun ok => ?_, fun ⟨e⟩ => E.blind_of_embedding e⟩
  obtain ⟨color, sep⟩ := E.blind_coloring ok
  refine ⟨⟨color, fun d b eq => ?_⟩⟩
  obtain ⟨x, hx, hy⟩ := all d b
  exact sep d b eq _ hx hy

end Rati.Physics.EditAction
