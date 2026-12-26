/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlHiddenPair
import Mathlib.Basic.Finite.Sum

/-!
# Computing physical factors from changes of one input at a time

Connect a visible bit to a residual flag if flipping just that bit can
change its guard. On a finite device with nonconstant guards these
connected components are the intrinsic factors, accounting for all
physical splits. The action on the strongest guarantees has instead
one factor per display bit.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Hidden

open Embedded ControlFactors

variable {I J Q : Type} {G : J → Bits I → Bool} {B : Set I} {C : Set J}

/-- Two displays differing only at i make the test outcomes different. -/
def Essential (f : Bits I → Bool) (i : I) : Prop :=
  ∃ x y, (∀ k, k ≠ i → x k = y k) ∧ f x ≠ f y

private theorem follows [Finite I] (f : Bits I → Bool) (D : Set I) :
    (∀ x y, f (splice D x y) = f x) ↔ ∀ i, Essential f i → i ∈ D := by
  classical
  constructor
  · rintro keep i ⟨x, y, only, diff⟩
    by_contra out
    have eq : splice D x y = y := by
      funext k
      by_cases hk : k ∈ D
      · rw [splice_inside hk, only k (fun same => out (same ▸ hk))]
      · exact splice_outside hk
    exact diff ((keep x y).symm.trans (congrArg f eq))
  · intro all x y
    apply toggle_induction (fun v => f (splice D x v) = f x) x (by rw [same])
    intro v ih i
    by_cases hi : i ∈ D
    · have eq : splice D x (toggle v i true) = splice D x v := by
        funext k
        by_cases hk : k ∈ D
        · rw [splice_inside hk, splice_inside hk]
        · rw [splice_outside hk, splice_outside hk]
          simp [toggle, show k ≠ i from fun e => hk (e.symm ▸ hi)]
      rwa [eq]
    · refine Eq.trans ?_ ih
      by_contra diff
      refine hi (all i ⟨_, _, ?_, diff⟩)
      intro k ne
      by_cases hk : k ∈ D <;> simp [hk, toggle, ne]

theorem local_iff [Finite I] :
    Local G B C ↔ ∀ i j, Essential (G j) i → (i ∈ B ↔ j ∈ C) := by
  have other (j) : (∀ x y, G j (splice B x y) = G j y) ↔
      ∀ i, Essential (G j) i → i ∉ B := by
    have eq (x y : Bits I) : splice B x y = splice Bᶜ y x := by
      funext i
      by_cases hi : i ∈ B <;> simp [splice, hi]
    refine Iff.trans ?_ (follows (G j) Bᶜ)
    exact ⟨fun h x y => by rw [← eq, h], fun h x y => by rw [eq, h]⟩
  constructor
  · intro ok i j link
    exact ⟨fun hi => by_contra fun hj => (other j).mp (ok.right j hj) i link hi,
      fun hj => (follows (G j) B).mp (ok.left j hj) i link⟩
  · exact fun all => ⟨fun j hj => (follows (G j) B).mpr fun i l => (all i j l).mpr hj,
      fun j hj => (other j).mpr fun i l => mt (all i j l).mp hj⟩

def edge (G : J → Bits I → Bool) : I ⊕ J → I ⊕ J → Prop
  | .inl i, .inr j => Essential (G j) i
  | _, _ => False

def components (G : J → Bits I → Bool) : Setoid (I ⊕ J) :=
  ⟨Relation.EqvGen (edge G), Relation.EqvGen.is_equivalence _⟩

/-- Membership on either sort of vertex. -/
def takes (B : Set I) (C : Set J) : I ⊕ J → Prop := Sum.elim (· ∈ B) (· ∈ C)

theorem components_iff [Finite I] :
    Local G B C ↔ ∀ s t, (components G).r s t → (takes B C s ↔ takes B C t) := by
  rw [local_iff]
  constructor
  · intro all s t path
    change Relation.EqvGen (edge G) s t at path
    induction path with
    | rel s t link =>
      cases s <;> cases t <;> first | exact all _ _ link | exact False.elim link
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r
  · exact fun all i j l => all (.inl i) (.inr j) (Relation.EqvGen.rel _ _ l)

def bit (x : State I J) : I ⊕ J → Bool := Sum.elim x.1 x.2

def part (group : I ⊕ J → Q) (q : Q) (x : State I J) (i : {k // group k = q}) :=
  bit x i.val

theorem on_parts (group : I ⊕ J → Q) (D : Set Q) :
    ControlFamily.On (part group)
      (select {i | group (.inl i) ∈ D} {j | group (.inr j) ∈ D}) D := by
  intro x y
  constructor
  · intro q hq
    funext k
    have h : group k.val ∈ D := k.property.symm ▸ hq
    rcases k with ⟨i | j, _⟩ <;> exact splice_inside h
  · intro q hq
    funext k
    have h : group k.val ∉ D := k.property.symm ▸ hq
    rcases k with ⟨i | j, _⟩ <;> exact splice_outside h

variable [DecidableEq J] [Finite I] [Finite J]

/-- Any labelling with exactly the right unions of classes exhibits
the finest physical product. The grouping of states and transformations
is certified together. -/
theorem Varies.product (active : Varies G) (group : I ⊕ J → Q)
    (onto : Function.Surjective group)
    (cuts : ∀ B C, Local G B C ↔ ∀ s t, group s = group t → (takes B C s ↔ takes B C t)) :
    (device G).actions.ProductView (part group) := by
  let _ : Finite Q := Finite.of_surjective _ onto
  apply ControlFamily.ProductView.of_singletons
  · intro x y eq
    have same (k) := congrFun (congrFun eq (group k)) ⟨k, rfl⟩
    exact Prod.ext (funext fun i => same (.inl i)) (funext fun j => same (.inr j))
  · intro q
    obtain ⟨k, rfl⟩ := onto q
    refine ⟨(fun _ => false, fun _ => false), (fun _ => true, fun _ => true), fun eq => ?_⟩
    have bad := congrFun eq ⟨k, rfl⟩
    cases k <;> exact Bool.false_ne_true bad
  · intro q
    refine ⟨_, Local.split ((cuts _ _).mpr ?_), on_parts group {q}⟩
    intro s t eq
    cases s <;> cases t <;> exact Iff.of_eq (congrArg (· ∈ ({q} : Set Q)) eq)
  · intro d h
    obtain ⟨U, V, ok, rfl⟩ := (active.split_iff _).mp h
    let D := group '' {s | takes U V s}
    have mem (k) : group k ∈ D ↔ takes U V k := by
      constructor
      · rintro ⟨t, ht, eq⟩
        exact ((cuts _ _).mp ok t k eq).mp ht
      · exact fun hk => ⟨k, hk, rfl⟩
    have left : {i | group (.inl i) ∈ D} = U := Set.ext fun i => mem (.inl i)
    have right : {j | group (.inr j) ∈ D} = V := Set.ext fun j => mem (.inr j)
    exact ⟨D, by simpa only [left, right] using on_parts group D⟩

theorem Varies.graph (active : Varies G) :
    (device G).actions.ProductView (part (Quotient.mk (components G))) := by
  apply active.product _ Quotient.mk_surjective
  intro U V
  simp only [Quotient.eq]
  exact components_iff

noncomputable def visiblePart (G : J → Bits I → Bool) (i : I) (m : (device G).Mark) :=
  (writable G).label.symm m i

/-- Every guard family gives the same canonical product of guarantees. -/
theorem mark_product (G : J → Bits I → Bool) :
    (device G).onMarks.actions.ProductView (V := fun _ => Bool) (visiblePart G) := by
  let p := writable G
  let _ := (device G).mark_nonempty
  have inverse : (display I J).Presents (device G).onMarks p.label.symm := by
    constructor
    · intro m a
      obtain ⟨v, rfl⟩ := p.label.surjective m
      rw [← (p.name_action _ (read_step G)).respects, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]
    · exact ⟨[], fun v => p.label.symm.surjective v⟩
  apply ControlFamily.ProductView.of_singletons
  · exact fun _ _ eq => p.label.symm.injective eq
  · intro i
    refine ⟨p.label (fun _ => false), p.label (fun _ => true), ?_⟩
    simp [visiblePart]
  · intro i
    refine ⟨_, marks_split G {i}, fun x y => ⟨fun j hj => ?_, fun j hj => ?_⟩⟩
    · simp only [visiblePart, WritablePart.rename, Equiv.symm_apply_apply, splice_inside hj]
    · simp only [visiblePart, WritablePart.rename, Equiv.symm_apply_apply,
        splice_outside (show j ∉ ({i} : Set I) from hj)]
  · intro d h
    let c (x y) := p.label.symm (d (p.label x) (p.label y))
    have eq (x y) : p.label.symm (d x y) = c (p.label.symm x) (p.label.symm y) := by
      simp [c]
    obtain ⟨D, same⟩ := display_selects (inverse.descend p.label.symm.surjective h eq)
    refine ⟨D, fun x y => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · exact (congrFun ((eq x y).trans (congrFun (congrFun same _) _)) i).trans (splice_inside hi)
    · exact (congrFun ((eq x y).trans (congrFun (congrFun same _) _)) i).trans (splice_outside hi)

end Rati.Physics.EditAction.Hidden
