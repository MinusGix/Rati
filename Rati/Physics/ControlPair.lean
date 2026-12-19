/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMarkLift

/-!
# A pair criterion for physical factorization without reset

Run the same edit on two copies. Suppose every undirected component of
that pair graph contains a diagonal pair. If each state is covered by
a minimum image, each split of the strongest guarantees has at most one
physical lift. Moreover all physical splits satisfy interchange, so they
admit a unique finest product in finite systems.

Two copies suffice for the four-input interchange law. The masked words
for one split allow each of two pairs to move independently. Equality can
also be propagated backwards, because the two candidate results belong
to a common minimum image, where every word is injective.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded

variable {X A : Type} (E : EditAction X A)

/-- Two copies driven by the same edit. -/
def paired : EditAction (X × X) A := ⟨fun z a => (E.move z.1 a, E.move z.2 a)⟩

/-- Every component for the joint edits meets the diagonal. Paths may
traverse edges in either direction. -/
def Diagonal : Prop := ∀ x y, ∃ z, E.paired.env (x, y) = E.paired.env (z, z)

/-- Proof by propagation from the diagonal. -/
theorem diagonal_iff :
    E.Diagonal ↔ ∀ P : X → X → Prop, (∀ x, P x x) →
      (∀ x y a, P x y ↔ P (E.move x a) (E.move y a)) → ∀ x y, P x y := by
  constructor
  · intro ok P seed step x y
    obtain ⟨z, eq⟩ := ok x y
    obtain ⟨f, rule, _⟩ := (E.paired.invariant_iff (fun t => P t.1 t.2)).mp
      (fun t a => propext (step t.1 t.2 a).symm)
    have same : P x y = P z z :=
      (congrFun rule (x, y)).symm.trans ((congrArg f eq).trans (congrFun rule (z, z)))
    exact same.symm ▸ seed z
  · intro ind
    apply ind (fun x y => ∃ z, E.paired.env (x, y) = E.paired.env (z, z)) (fun x => ⟨x, rfl⟩)
    intro x y a
    rw [show E.paired.env (E.move x a, E.move y a) = _ from E.paired.fixed (x, y) a]

variable {E}

theorem diagonal_of_merges (h : ∀ x y, ∃ w, E.execute w x = E.execute w y) : E.Diagonal := by
  apply E.diagonal_iff.mpr
  intro P seed step x y
  obtain ⟨w, eq⟩ := h x y
  induction w generalizing x y with
  | nil => change x = y at eq; rw [eq]; exact seed y
  | cons a w ih => exact (step _ _ a).mpr (ih _ _ eq)

variable [Finite X] {d e : X → X → X}

/-- Equality between two candidates in the same mark can be tested after
any word, even if that word is many-to-one on the whole state space. -/
theorem Mark.reflect (b : E.Mark) {x y} (hx : x ∈ b.val) (hy : y ∈ b.val) (w : List A) :
    x = y ↔ E.execute w x = E.execute w y :=
  ⟨congrArg _, (b.property.transport w).injOn hx hy⟩

omit [Finite X] in
theorem Covered.mark (all : E.Covered) (x : X) : ∃ b : E.Mark, x ∈ b.val := by
  obtain ⟨B, ok, hx⟩ := all x
  exact ⟨⟨B, ok⟩, hx⟩

/-- A diagonal pair starts with a known answer. Along every edge the
choice of mark specifies the bijection transporting the answer. -/
theorem Diagonal.unique (ok : E.Diagonal) (all : E.Covered)
    (h : E.actions.Split d) (g : E.actions.Split e)
    (same : combineMarks h = combineMarks g) : d = e := by
  suffices ∀ x y, d x y = e x y from funext fun x => funext (this x)
  apply E.diagonal_iff.mp ok (fun x y => d x y = e x y) (fun x => (h.diag x).trans (g.diag x).symm)
  intro x y a
  obtain ⟨b, hx⟩ := all.mark x
  obtain ⟨c, hy⟩ := all.mark y
  have mem : e x y ∈ (combineMarks h b c).val := by
    rw [same]
    exact ⟨x, hx, y, hy, rfl⟩
  exact ((combineMarks h b c).reflect ⟨x, hx, y, hy, rfl⟩ mem [a]).trans
    (by change E.actions.run [a] () _ = E.actions.run [a] () _ ↔ _
        rw [h.preserve, g.preserve]
        rfl)

variable [Nonempty X]

private theorem mixed_mem (all : E.Covered) (h : E.actions.Split d) (g : E.actions.Split e)
    (x y z w : X) :
    ∃ b : E.Mark, d (e x y) (e z w) ∈ b.val ∧ e (d x z) (d y w) ∈ b.val := by
  obtain ⟨a, hx⟩ := all.mark x
  obtain ⟨b, hy⟩ := all.mark y
  obtain ⟨c, hz⟩ := all.mark z
  obtain ⟨f, hw⟩ := all.mark w
  refine ⟨combineMarks h (combineMarks g a b) (combineMarks g c f),
    ⟨_, ⟨x, hx, y, hy, rfl⟩, _, ⟨z, hz, w, hw, rfl⟩, rfl⟩, ?_⟩
  rw [marks_interchange h g]
  exact ⟨_, ⟨x, hx, z, hz, rfl⟩, _, ⟨y, hy, w, hw, rfl⟩, rfl⟩

/-- A noncommuting pair of physical splits would require an undirected
pair component disjoint from the diagonal. -/
theorem Diagonal.compatible (ok : E.Diagonal) (all : E.Covered) : E.actions.Compatible := by
  intro d h e g
  let P (x y z w) := d (e x y) (e z w) = e (d x z) (d y w)
  have localE (a x y) : E.execute a (e x y) = e (E.execute a x) (E.execute a y) :=
    g.preserve a () x y
  have move (u v : List A) (x y z w) :
      P x y z w ↔ P (E.execute u x) (E.execute u y) (E.execute v z) (E.execute v w) := by
    obtain ⟨k, mix⟩ := mixes h u v
    obtain ⟨b, l, r⟩ := mixed_mem all h g x y z w
    refine (b.reflect l r k).trans ?_
    rw [mix, localE, localE, localE, mix, mix]
  have seed (x) : ∀ z w, P x x z w := by
    apply E.diagonal_iff.mp ok _ (fun z => ?_) (fun z w a => move [] [a] x x z w)
    simp only [P, g.diag]
  intro x y z w
  exact E.diagonal_iff.mp ok (fun s t => P s t z w) (fun s => seed s z w)
    (fun s t a => move [a] [] s t z w) x y

theorem Diagonal.product (ok : E.Diagonal) (all : E.Covered) : E.actions.HasProduct :=
  E.actions.finite_product_iff.mpr (ok.compatible all)

end Rati.Physics.EditAction
