/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlWritable

/-!
# A canonical presentation even when the strongest guarantees overlap

Mark each state with a minimum image containing it. The mark can always
be set independently of the start. The actual state travels bijectively
between the corresponding minimum images. Forgetting the mark preserves
and reflects every attainable guarantee on the physical state.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X Y A : Type} (E : EditAction X A)

/-- An implementation of the edits. Its projected state space may omit
initial possibilities, provided the original action can itself guarantee
entry into that space. -/
structure Presents (P : EditAction Y A) (project : Y → X) : Prop where
  respects : ∀ y a, project (P.move y a) = E.move (project y) a
  enters : E.Can (Set.range project)

namespace Presents

variable {E} {P : EditAction Y A} {project : Y → X} (h : E.Presents P project)
include h

theorem execute (w : List A) (y : Y) : project (P.execute w y) = E.execute w (project y) := by
  induction w generalizing y with
  | nil => rfl
  | cons a w ih =>
    change project (P.execute w (P.move y a)) = E.execute w (E.move (project y) a)
    rw [ih, h.respects]

/-- The same suffix works on the original state space after entry.
This is an unbounded preparation result, with no claim about costs. -/
theorem can_iff (D : Set X) : E.Can D ↔ P.Can (project ⁻¹' D) := by
  constructor
  · rintro ⟨w, ok⟩
    exact ⟨w, fun y => by rw [Set.mem_preimage, h.execute]; exact ok _⟩
  · rintro ⟨w, ok⟩
    obtain ⟨u, enter⟩ := h.enters
    refine ⟨u ++ w, fun x => ?_⟩
    obtain ⟨y, hy⟩ := enter x
    rw [execute_append, ← hy, ← h.execute]
    exact ok y

/-- Test the actual ordinary law after forgetting implementation details. -/
theorem intervention_iff (step : X → X) (f : ℕ → E.Context → E.Context) :
    f ∈ E.interventions step ↔ ∃ w, ∀ y n, E.observe step (project (P.execute w y)) n =
      f n (E.env (project y)) := by
  rw [E.mem_interventions, h.can_iff]
  simp only [Can, Set.mem_preimage, Set.mem_ofPred_eq, h.execute, env_execute]

end Presents

abbrev Mark := {D : Set X // E.MinimalImage D}

/-- Different histories of preparation may supply different marks for
the very same physical state. -/
@[ext] structure Marked where
  mark : E.Mark
  state : X
  mem : state ∈ mark.val

variable [Finite X]

instance finiteMarked : Finite E.Marked :=
  Finite.of_injective (fun p : E.Marked => (p.mark, p.state))
    (fun _ _ eq => Marked.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq))

/-- The dynamics of the sets alone. -/
def nextMark (d : E.Mark) (a : A) : E.Mark := ⟨_, d.property.follow [a]⟩

/-- Advance the remembered set and the actual state by the same edit. -/
def marked : EditAction E.Marked A where
  move p a := ⟨E.nextMark p.mark a, E.move p.state a, p.state, p.mem, rfl⟩

theorem marked_exec (p : E.Marked) (w : List A) :
    (E.marked.execute w p).mark.val = E.execute w '' p.mark.val := by
  induction w generalizing p with
  | nil => exact (Set.image_id _).symm
  | cons a w ih =>
    exact (ih (E.marked.move p a)).trans (Set.image_image ..)

theorem marked_presents : E.Presents E.marked Marked.state := by
  refine ⟨fun _ _ => rfl, ?_⟩
  obtain ⟨w, best⟩ := E.exists_minimum
  let d : E.Mark := ⟨_, (E.minimal_iff_minimum _).mpr ⟨w, best, rfl⟩⟩
  exact ⟨w, fun x => ⟨⟨d, _, ⟨x, rfl⟩⟩, rfl⟩⟩

/-- The first coordinate of this presentation can always be written
and each edit transports its residual uncertainty bijectively. -/
theorem mark_writable : E.marked.WritablePart Marked.mark := by
  constructor
  · intro d
    obtain ⟨w, hit⟩ := d.property.realized
    refine ⟨w, fun p => Subtype.ext ?_⟩
    obtain ⟨u, eq⟩ := p.mark.property.realized
    rw [marked_exec, ← eq, ← image_append, d.property.after hit]
  · intro p a
    have update (q : E.Marked) (same : q.mark = p.mark) :
        (E.marked.move q a).mark = (E.marked.move p a).mark :=
      Subtype.ext (congrArg (fun d : E.Mark => E.execute [a] '' d.val) same)
    have mem (q : E.Marked) (same : q.mark = p.mark) : q.state ∈ p.mark.val :=
      same ▸ q.mem
    refine ⟨fun q eq => update q eq, fun x hx y hy eq => ?_, ?_⟩
    · exact Marked.ext (Eq.trans hx (Eq.symm hy))
        ((p.mark.property.transport [a]).injOn (mem x hx) (mem y hy)
          (congrArg Marked.state eq))
    · intro q eq
      have target : q.state ∈ E.execute [a] '' p.mark.val := by
        change q.mark = _ at eq
        change q.state ∈ (E.marked.move p a).mark.val
        exact eq ▸ q.mem
      obtain ⟨x, hx, hit⟩ := target
      exact ⟨⟨p.mark, x, hx⟩, rfl, Marked.ext (Eq.symm eq) hit⟩

omit [Finite X] in
theorem marked_injective_iff :
    Function.Injective (Marked.state (E := E)) ↔ E.Separated := by
  refine ⟨fun h D B hd hb x hx hy => ?_, fun sep p q eq => ?_⟩
  · have same := h (a₁ := ⟨⟨D, hd⟩, x, hx⟩) (a₂ := ⟨⟨B, hb⟩, x, hy⟩) rfl
    exact congrArg (fun z => z.mark.val) same
  · exact Marked.ext (Subtype.ext (sep _ _ p.mark.property q.mark.property p.state p.mem
      (eq.symm ▸ q.mem))) eq

omit [Finite X] in
theorem marked_surjective_iff :
    Function.Surjective (Marked.state (E := E)) ↔ E.Covered := by
  constructor
  · intro h x
    obtain ⟨p, rfl⟩ := h x
    exact ⟨_, p.mark.property, p.mem⟩
  · intro h x
    obtain ⟨D, hd, hx⟩ := h x
    exact ⟨⟨⟨D, hd⟩, x, hx⟩, rfl⟩

end Rati.Physics.EditAction
