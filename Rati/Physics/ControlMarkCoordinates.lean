/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkLift

/-!
# Recognizing the guarantee factors in writable coordinates

Every fully writable part with bijective residual transport is exactly
the minimum-image system. A physical split agrees with a proposed split
of those values precisely when it has the specified pointwise action on
the writable coordinate.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X V A : Type} {E : EditAction X A} {read : X → V}

namespace WritablePart

variable [Nonempty X] (p : E.WritablePart read)

/-- Give the strongest guarantees their original writable names. -/
noncomputable def label : V ≃ E.Mark := by
  apply Equiv.ofBijective (fun v => ⟨_, p.minimal v⟩)
  constructor
  · intro u v eq
    obtain ⟨x, hit⟩ := p.onto u
    have same : {x | read x = u} = {x | read x = v} := congrArg Subtype.val eq
    have mem : x ∈ {x | read x = u} := hit
    rw [same] at mem
    exact hit.symm.trans mem
  · intro d
    obtain ⟨v, _, eq⟩ := p.captures.fiber d.property
    exact ⟨v, Subtype.ext eq.symm⟩

theorem label_mem (x : X) (v : V) : x ∈ (p.label v).val ↔ read x = v := Iff.rfl

theorem read_mem (x : X) (d : E.Mark) : x ∈ d.val ↔ read x = p.label.symm d := by
  obtain ⟨v, rfl⟩ := p.label.surjective d
  rw [Equiv.symm_apply_apply, label_mem]

noncomputable def rename (c : V → V → V) (d b : E.Mark) :=
  p.label (c (p.label.symm d) (p.label.symm b))

variable [Finite X]

theorem name_action (T : EditAction V A)
    (step : ∀ x a, read (E.move x a) = T.move (read x) a) :
    E.onMarks.Presents T p.label := by
  constructor
  · intro v a
    obtain ⟨x, rfl⟩ := p.onto v
    apply Subtype.ext
    change {z | read z = T.move (read x) a} = (fun z => E.move z a) '' {z | read z = read x}
    rw [← step, (p.bij _ _).image_eq]
  · exact ⟨[], fun d => p.label.surjective d⟩

/-- Transfer a concrete split to the intrinsic mark system. -/
theorem split_rename {T : EditAction V A} (step : ∀ x a, read (E.move x a) = T.move (read x) a)
    {c : V → V → V} (ok : T.actions.Split c) : E.onMarks.actions.Split (p.rename c) :=
  (p.name_action T step).descend p.label.surjective ok
    (fun _ _ => by simp only [rename, Equiv.symm_apply_apply])

/-- Conversely test whether a physical split produces this mark split. -/
theorem agrees_iff {d : X → X → X} (h : E.actions.Split d) (c : V → V → V) :
    combineMarks h = p.rename c ↔ ∀ x y, read (d x y) = c (read x) (read y) := by
  rw [combineMarks_iff]
  constructor
  · intro eq x y
    have mem := eq (p.label (read x)) (p.label (read y)) x rfl y rfl
    simpa only [rename, label_mem, Equiv.symm_apply_apply] using mem
  · intro eq a b x hx y hy
    rw [rename, label_mem, eq, (p.read_mem x a).mp hx, (p.read_mem y b).mp hy]

end WritablePart
end Rati.Physics.EditAction
