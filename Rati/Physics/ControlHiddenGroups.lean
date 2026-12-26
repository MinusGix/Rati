/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlHiddenGraph

/-!
# Every grouping of the visible factors can occur

Use one residual flag per visible bit. Test j toggles flag j if the
display bits in j's class are all true. Changing the grouping changes
neither the physical state type nor the command type. It leaves the
image of every word unchanged while realizing the specified physical
factors exactly.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Hidden

open Embedded ControlFactors

variable {I Q : Type} [Fintype I] [DecidableEq Q] (group : I → Q)

def grouped (j : I) (v : Bits I) : Bool :=
  decide (∀ i, group i = group j → v i = true)

theorem grouped_varies : Varies (grouped group) := by
  intro j
  refine ⟨fun _ => true, fun _ => false, by simp [grouped], ?_⟩
  simp only [grouped, decide_eq_false_iff_not]
  exact fun h => Bool.false_ne_true (h j rfl)

theorem essential_grouped (i j : I) : Essential (grouped group j) i ↔ group i = group j := by
  classical
  constructor
  · rintro ⟨x, y, only, ne⟩
    by_contra diff
    apply ne
    apply Bool.eq_iff_iff.mpr
    simp only [grouped, decide_eq_true_eq]
    have eq (k) (h : group k = group j) : x k = y k :=
      only k fun e => diff (e ▸ h)
    exact ⟨fun all k hk => (eq k hk).symm.trans (all k hk),
      fun all k hk => (eq k hk).trans (all k hk)⟩
  · intro eq
    let y (k : I) := if k = i then false else true
    refine ⟨fun _ => true, y, fun k hk => by simp [y, hk], fun same => ?_⟩
    have hy : grouped group j y = true := same.symm.trans (by simp [grouped])
    have onI := (of_decide_eq_true hy) i eq
    simp [y] at onI

theorem local_grouped (B C : Set I) :
    Local (grouped group) B C ↔
      B = C ∧ ∀ i j, group i = group j → (i ∈ B ↔ j ∈ B) := by
  rw [local_iff]
  simp only [essential_grouped]
  constructor
  · intro h
    have eq : B = C := Set.ext fun i => h i i rfl
    exact ⟨eq, fun i j same => (h i j same).trans (h j j rfl).symm⟩
  · rintro ⟨rfl, h⟩
    exact h

variable [DecidableEq I]

/-- Every mark cut exists. It comes from the physical system precisely
when it is a union of the chosen classes. -/
theorem lift_grouped (B : Set I) :
    (∃ d, ∃ h : (device (grouped group)).actions.Split d,
      combineMarks h = (writable (grouped group)).rename (splice B)) ↔
        ∀ i j, group i = group j → (i ∈ B ↔ j ∈ B) := by
  rw [marks_lift_iff]
  simp only [local_grouped]
  exact ⟨fun ⟨_, _, ok⟩ => ok, fun ok => ⟨B, rfl, ok⟩⟩

theorem split_grouped (d : State I I → State I I → State I I) :
    (device (grouped group)).actions.Split d ↔
      ∃ B : Set I, (∀ i j, group i = group j → (i ∈ B ↔ j ∈ B)) ∧ d = select B B := by
  rw [(grouped_varies group).split_iff]
  simp only [local_grouped]
  constructor
  · rintro ⟨B, _, ⟨rfl, same⟩, eq⟩
    exact ⟨B, same, eq⟩
  · exact fun ⟨B, same, eq⟩ => ⟨B, B, ⟨rfl, same⟩, eq⟩

/-- The physical product has one factor per group, each containing both
the visible bits and the flags with that group label. -/
theorem group_product (onto : Function.Surjective group) :
    (device (grouped group)).actions.ProductView (part (Sum.elim group group)) := by
  refine (grouped_varies group).product _ (fun q => ?_) (fun B C => ?_)
  · obtain ⟨i, rfl⟩ := onto q
    exact ⟨.inl i, rfl⟩
  · rw [local_grouped]
    constructor
    · rintro ⟨rfl, cut⟩ (i | i) (j | j) eq <;> exact cut i j eq
    · intro same
      exact ⟨Set.ext fun i => same (.inl i) (.inr i) rfl,
        fun i j => same (.inl i) (.inl j)⟩

end Rati.Physics.EditAction.Hidden
