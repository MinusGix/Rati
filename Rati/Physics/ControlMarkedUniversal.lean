/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarked

/-!
# Universality of the marked presentation

Every edit implementation that admits a fully writable coordinate with
bijective residual dynamics and reflects the attainable physical goals
maps uniquely and surjectively onto the marked presentation. The map
must preserve the actual physical state and commute with the edits.
It need not be required to preserve any chosen coordinate.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Presents

variable {X Y A V : Type} {E : EditAction X A} {P : EditAction Y A}
  {project : Y → X} (h : E.Presents P project) [Finite X]

include h

/-- The projection of each minimum image is a minimum image. Prefix
a minimum-rank word in the target before preparing the source image. -/
theorem minimal {B} (ok : P.MinimalImage B) : E.MinimalImage (project '' B) := by
  obtain ⟨v, best⟩ := E.exists_minimum
  obtain ⟨w, hit⟩ := ok.realized
  have sub : project '' B ⊆ E.image (v ++ w) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← ok.after hit v] at hy
    obtain ⟨z, rfl⟩ := hy
    exact ⟨_, (h.execute _ z).symm⟩
  have reached := (h.can_iff (project '' B)).mpr
    (show P.Can _ from ⟨w, fun y => ⟨_, by rw [← hit]; exact ⟨y, rfl⟩, rfl⟩⟩)
  have min := (E.minimal_iff_minimum _).mpr ⟨_, E.minimum_append best w, rfl⟩
  rwa [Set.Subset.antisymm sub (min.2 _ sub reached)]

variable [Nonempty Y] {read : Y → V} (p : P.WritablePart read)

/-- The unique candidate sends the cell of a writable value to its
physical image. -/
def lift (y : Y) : E.Marked :=
  ⟨⟨_, h.minimal (p.minimal (read y))⟩, project y, y, rfl, rfl⟩

include p

theorem lift_respects (y : Y) (a : A) :
    h.lift p (P.move y a) = E.marked.move (h.lift p y) a := by
  refine Marked.ext (Subtype.ext ?_) (h.respects y a)
  change project '' {z | read z = read (P.move y a)} =
    E.execute [a] '' (project '' {z | read z = read y})
  rw [← (p.bij y a).image_eq, Set.image_image, Set.image_image]
  exact congrArg (· '' {z | read z = read y}) (funext fun z => h.respects z a)

theorem lift_onto : Function.Surjective (h.lift p) := by
  intro z
  obtain ⟨v, _, hit⟩ := (p.captures _).mp ((h.can_iff _).mp z.mark.property.1)
  have sub : project '' {y | read y = v} ⊆ z.mark.val := by
    rintro _ ⟨y, hy, rfl⟩
    exact hit y hy
  have eq := Set.Subset.antisymm sub (z.mark.property.2 _ sub (h.minimal (p.minimal v)).1)
  have mem := z.mem
  rw [← eq] at mem
  obtain ⟨y, hy, same⟩ := mem
  refine ⟨y, Marked.ext (Subtype.ext ?_) same⟩
  change read y = v at hy
  change project '' {b | read b = read y} = z.mark.val
  rwa [hy]

omit h in
/-- Commutation alone forces the remembered minimum image to be
constant on every source cell. -/
theorem mark_constant (g : Y → E.Marked)
    (move : ∀ y a, g (P.move y a) = E.marked.move (g y) a)
    {y z} (same : read z = read y) : (g z).mark = (g y).mark := by
  have play (w : List A) (x : Y) : g (P.execute w x) = E.marked.execute w (g x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
      change g (P.execute w (P.move x a)) = E.marked.execute w (E.marked.move (g x) a)
      rw [ih, move]
  obtain ⟨u, hit⟩ := E.mark_writable.write (g y).mark
  have ok : P.Resettable (fun t => (g t).mark) := by
    refine ⟨fun a b eq i => ?_, u, fun a b => ?_⟩
    · rw [move, move]
      exact E.mark_writable.stable _ _ eq i
    · rw [play, play, hit, hit]
  obtain ⟨f, eq, _⟩ := ok.factors
  exact (congrFun eq z).symm.trans
    ((congrArg f ((p.same_code z y).mp same)).trans (congrFun eq y))

theorem lift_unique (g : Y → E.Marked)
    (over : ∀ y, (g y).state = project y)
    (move : ∀ y a, g (P.move y a) = E.marked.move (g y) a) :
    g = h.lift p := by
  refine funext fun y => Marked.ext (Subtype.ext ?_) (over y)
  have sub : (h.lift p y).mark.val ⊆ (g y).mark.val := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← over z, ← mark_constant p g move (y := y) (z := z) hz]
    exact (g z).mem
  exact Set.Subset.antisymm ((g y).mark.property.2 _ sub (h.lift p y).mark.property.1) sub

/-- A unique map over the physical state space. It is automatically
onto, so the marked system is also smallest by number of states. -/
theorem universal :
    ∃! g : Y → E.Marked, (∀ y, (g y).state = project y) ∧
      (∀ y a, g (P.move y a) = E.marked.move (g y) a) :=
  ⟨h.lift p, ⟨fun _ => rfl, h.lift_respects p⟩, fun g ok => h.lift_unique p g ok.1 ok.2⟩

theorem smallest [Fintype Y] [Fintype E.Marked] :
    Fintype.card E.Marked ≤ Fintype.card Y :=
  Fintype.card_le_of_surjective _ (h.lift_onto p)

end Rati.Physics.EditAction.Presents
