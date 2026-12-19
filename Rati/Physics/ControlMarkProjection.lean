/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkFactors

/-!
# Exactly which cuts of the strongest guarantees lift?

The function assigning guarantee factors to physical factors determines
all liftable cuts, the factor information in a projected minimum image,
and whether two physical splits can induce the same split of guarantees.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded ControlFamily

variable {X A I J : Type} {E : EditAction X A} {V : I → Type} {W : J → Type}
    {v : (i : I) → X → V i} {w : (j : J) → E.Mark → W j} {q : J → I}
    [Finite X] [Nonempty X] (p : E.actions.ProductView v)
    (m : E.onMarks.actions.ProductView w) (assignment : Assigns v w q)

include p m assignment

omit [Nonempty X] in
/-- A split on marks has some physical realization precisely when its
chosen factors form a union of fibers of the assignment. -/
theorem Assigns.lift_iff {c : E.Mark → E.Mark → E.Mark} {C : Set J} (sel : On w c C) :
    (∃ d, ∃ h : E.actions.Split d, combineMarks h = c) ↔ ∃ B, q ⁻¹' B = C := by
  constructor
  · rintro ⟨d, h, rfl⟩
    obtain ⟨B, ok⟩ := p.covers d h
    exact ⟨B, m.unique_set (assignment _ h B ok) sel⟩
  · rintro ⟨B, rfl⟩
    obtain ⟨d, h, ok⟩ := p.realizes B
    exact ⟨_, h, m.unique_pick (assignment _ h B ok) sel⟩

/-- Project a minimum image onto one physical factor. Its set of
possible values determines and is determined by the associated group
of mark coordinates. Even inclusion forces equality. -/
theorem Assigns.projection (i : I) (a b : E.Mark) :
    v i '' a.val ⊆ v i '' b.val ↔ ∀ j, q j = i → w j a = w j b := by
  obtain ⟨d, h, sel⟩ := p.realizes {i}
  have onM := assignment _ h _ sel
  have eq : combineMarks h a b = b ↔ ∀ j, q j = i → w j a = w j b := by
    constructor
    · exact fun same j hj => ((onM a b).1 j hj).symm.trans (congrArg (w j) same)
    · intro same
      refine m.faithful (funext fun j => ?_)
      by_cases hi : q j = i
      · exact ((onM a b).1 j hi).trans (same j hi)
      · exact (onM a b).2 j hi
  rw [← eq]
  constructor
  · intro sub
    have incl : (combineMarks h a b).val ⊆ b.val := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨z, hz, same⟩ := sub ⟨x, hx, rfl⟩
      have swap : d x y = d z y := by
        refine p.faithful (funext fun k => ?_)
        by_cases e : k = i
        · subst k
          exact ((sel x y).1 i rfl).trans (same.symm.trans ((sel z y).1 i rfl).symm)
        · exact ((sel x y).2 k e).trans ((sel z y).2 k e).symm
      rw [swap, ← mark_diag h b]
      exact ⟨z, hz, y, hy, rfl⟩
    exact Subtype.ext (Set.Subset.antisymm incl
      (b.property.2 _ incl (combineMarks h a b).property.1))
  · intro same
    obtain ⟨y, hy⟩ := b.nonempty
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨d x y, same ▸ (show d x y ∈ (combineMarks h a b).val from ⟨x, hx, y, hy, rfl⟩),
      (sel x y).1 i rfl⟩

/-- A physical component is absent from the assignment exactly when all
strongest guarantees have the same projection onto it. -/
theorem Assigns.invisible (i : I) :
    i ∉ Set.range q ↔ ∀ a b : E.Mark, v i '' a.val = v i '' b.val := by
  constructor
  · intro miss a b
    have sub (x y) := (assignment.projection p m i x y).mpr
      (fun j hj => (miss ⟨j, hj⟩).elim)
    exact Set.Subset.antisymm (sub a b) (sub b a)
  · rintro same ⟨j, rfl⟩
    obtain ⟨a, b, ne⟩ := m.varies j
    exact ne ((assignment.projection p m _ a b).mp (same _ _).le j rfl)

omit [Nonempty X] in
/-- No invisible factors exactly when a physical split is uniquely
specified by the split it induces on marks. -/
theorem Assigns.onto_iff :
    Function.Surjective q ↔ ∀ d, ∀ h : E.actions.Split d, ∀ e, ∀ g : E.actions.Split e,
      combineMarks h = combineMarks g → d = e := by
  constructor
  · intro onto d h e g same
    obtain ⟨B, left⟩ := p.covers d h
    obtain ⟨C, right⟩ := p.covers e g
    have incl := assignment _ h _ left
    rw [same] at incl
    have eq := m.unique_set incl (assignment _ g _ right)
    have bc : B = C := by
      ext i
      obtain ⟨j, rfl⟩ := onto i
      exact show j ∈ q ⁻¹' B ↔ j ∈ q ⁻¹' C by rw [eq]
    subst C
    exact p.unique_pick left right
  · intro unique i
    by_contra miss
    obtain ⟨d, h, one⟩ := p.realizes {i}
    obtain ⟨e, g, zero⟩ := p.realizes ∅
    have empty : q ⁻¹' {i} = q ⁻¹' (∅ : Set I) := by
      ext j
      exact ⟨fun hj => (miss ⟨j, hj⟩).elim, fun hj => False.elim hj⟩
    have onM := assignment _ h _ one
    rw [empty] at onM
    obtain rfl := unique d h e g (m.unique_pick onM (assignment _ g _ zero))
    exact Set.singleton_ne_empty _ (p.unique_set one zero)

omit assignment in
/-- Under the pair condition, physical factors are precisely a grouping
of the guarantee factors. Both products exist by Diagonal.product and
marks_product. Here they may be given in any coordinates. -/
theorem Diagonal.grouping (ok : E.Diagonal) (all : E.Covered) :
    ∃! q, Assigns v w q ∧ Function.Surjective q := by
  obtain ⟨q, a, only⟩ := mark_factors p m
  exact ⟨q, ⟨a, (a.onto_iff p m).mpr (fun _ h _ g => ok.unique all h g)⟩,
    fun r hr => only r hr.1⟩

end Rati.Physics.EditAction
