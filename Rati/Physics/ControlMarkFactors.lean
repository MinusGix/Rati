/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPair
public import Rati.Physics.ControlFamilyCuts

/-!
# Which physical factor carries each factor of the strongest guarantees?

When the physical word action has a product, each factor of the canonical
mark product belongs to exactly one physical factor. Every physical cut
acts on marks by taking the inverse image along this function. The proof
uses only the projections of minimum images onto physical factors. It
does not require disjoint minimum images or coverage.
-/

@[expose] public section

namespace Rati.Physics

open Embedded ControlFactors

namespace Embedded.ControlFamily

variable {S K T I : Type} {R : ControlFamily S K T} {d e : S → S → S}
  {V : I → Type} {view : (i : I) → S → V i} {B C : Set I}
  (p : R.ProductView view)

include p

theorem ProductView.finite [Nonempty S] [Finite S] : Finite I := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨f, _, _⟩ := p.uniqueFactors x
  exact Finite.of_injective f f.injective

theorem ProductView.unique_set (a : On view d B) (b : On view d C) : B = C := by
  ext i
  obtain ⟨x, y, ne⟩ := p.varies i
  exact ⟨fun h => by_contra fun out => ne (((a x y).1 i h).symm.trans ((b x y).2 i out)),
    fun h => by_contra fun out => ne (((b x y).1 i h).symm.trans ((a x y).2 i out))⟩

theorem ProductView.unique_pick (a : On view d B) (b : On view e B) : d = e := by
  refine funext fun x => funext fun y => p.faithful (funext fun i => ?_)
  by_cases hi : i ∈ B
  · exact ((a x y).1 i hi).trans ((b x y).1 i hi).symm
  · exact ((a x y).2 i hi).trans ((b x y).2 i hi).symm

theorem ProductView.vary_one (i : I) :
    ∃ x y, view i x ≠ view i y ∧ ∀ j, j ≠ i → view j x = view j y := by
  obtain ⟨x, y, ne⟩ := p.varies i
  obtain ⟨d, _, onI⟩ := p.realizes {i}
  exact ⟨d x y, y, fun eq => ne (((onI x y).1 i rfl).symm.trans eq),
    fun j hj => (onI x y).2 j hj⟩

end Embedded.ControlFamily

namespace EditAction

open Embedded.ControlFamily

variable {X A I J : Type} {E : EditAction X A} {V : I → Type} {W : J → Type}
    {v : (i : I) → X → V i} {w : (j : J) → E.Mark → W j}

theorem Mark.nonempty [Nonempty X] (b : E.Mark) : b.val.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u, ok⟩ := b.property.1
  exact ⟨_, ok x⟩

variable [Finite X] [Nonempty X] (p : E.actions.ProductView v)
    (m : E.onMarks.actions.ProductView w)

include p

/-- The possible values of each physical coordinate determine a mark
completely. A minimum image is a rectangle on the physical factors. -/
theorem mark_rectangular (b : E.Mark) (x : X) :
    x ∈ b.val ↔ ∀ i, v i x ∈ v i '' b.val := by
  refine ⟨fun hx _ => ⟨_, hx, rfl⟩, fun all => ?_⟩
  let _ := p.finite
  let _ : Nonempty b.val := b.nonempty.to_subtype
  let out (i) (z : b.val) := v i z.val
  have cut (i) : Cut (states out) {i} := by
    obtain ⟨d, h, onI⟩ := p.realizes {i}
    let pick (y z : b.val) : b.val := ⟨d y.val z.val,
      (show d y.val z.val ∈ Set.image2 d b.val b.val from
        ⟨_, y.property, _, z.property, rfl⟩) |> (mark_diag h b).le⟩
    have sel : On out pick {i} := fun y z => onI y.val z.val
    exact sel.state
  have possible := combines_of_finiteCharacter out (finiteCharacter_of_finite _) cut
  have hit (i) : ∃ z : b.val, out i z = v i x := by
    obtain ⟨z, hz, eq⟩ := all i
    exact ⟨⟨z, hz⟩, eq⟩
  choose atI eq using hit
  obtain ⟨z, ok⟩ := possible atI
  exact (p.faithful (a₁ := z.val) (a₂ := x) (funext fun i => (ok i).trans (eq i))) ▸ z.property

theorem mark_eq_of_projections (a b : E.Mark)
    (sub : ∀ i, v i '' a.val ⊆ v i '' b.val) : a = b := by
  have incl : a.val ⊆ b.val := fun x hx => (mark_rectangular p b x).mpr
    fun i => sub i ⟨x, hx, rfl⟩
  exact Subtype.ext (Set.Subset.antisymm incl (b.property.2 _ incl a.property.1))

omit p in
/-- Every physical cut B selects exactly those guarantee factors whose
assigned physical factor lies in B. -/
def Assigns (v : (i : I) → X → V i) (w : (j : J) → E.Mark → W j) (q : J → I) : Prop :=
  ∀ d, ∀ h : E.actions.Split d, ∀ B, On v d B → On w (combineMarks h) (q ⁻¹' B)

include m

private theorem factor (j : J) :
    ∃ i, ∀ d, ∀ h : E.actions.Split d, ∀ B, On v d B → ∀ a b,
      (i ∈ B → w j (combineMarks h a b) = w j a) ∧
      (i ∉ B → w j (combineMarks h a b) = w j b) := by
  obtain ⟨a, b, ne, same⟩ := m.vary_one j
  have witness : ∃ i, ¬ v i '' a.val ⊆ v i '' b.val := by
    by_contra! sub
    exact ne (congrArg (w j) (mark_eq_of_projections p a b sub))
  obtain ⟨i, diff⟩ := witness
  refine ⟨i, fun d h B sel => ?_⟩
  obtain ⟨C, onC⟩ := m.covers _ (split_marks h)
  have left (hi : i ∈ B) : j ∈ C := by
    by_contra out
    have eq : combineMarks h a b = b := by
      refine m.faithful (funext fun k => ?_)
      by_cases hk : k ∈ C
      · exact ((onC a b).1 k hk).trans (same k (fun e => out (e ▸ hk)))
      · exact (onC a b).2 k hk
    obtain ⟨y, hy⟩ := b.nonempty
    apply diff
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, show d x y ∈ b.val from eq ▸
      (show d x y ∈ (combineMarks h a b).val from ⟨x, hx, y, hy, rfl⟩), (sel x y).1 i hi⟩
  have right (hi : i ∉ B) : j ∉ C := by
    intro hj
    have eq : combineMarks h b a = b := by
      refine m.faithful (funext fun k => ?_)
      by_cases hk : k ∈ C
      · exact (onC b a).1 k hk
      · exact ((onC b a).2 k hk).trans (same k (fun e => hk (e.symm ▸ hj)))
    obtain ⟨y, hy⟩ := b.nonempty
    apply diff
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, show d y x ∈ b.val from eq ▸
      (show d y x ∈ (combineMarks h b a).val from ⟨y, hy, x, hx, rfl⟩), (sel y x).2 i hi⟩
  exact fun x y => ⟨fun hi => (onC x y).1 j (left hi), fun hi => (onC x y).2 j (right hi)⟩

/-- A unique function from the mark factors to the physical ones.
Some physical factors may be entirely invisible to the guarantees. -/
theorem mark_factors : ∃! q, Assigns v w q := by
  choose q hits using factor p m
  have ok : Assigns v w q :=
    fun d h B sel a b => ⟨fun j => (hits j d h B sel a b).1, fun j => (hits j d h B sel a b).2⟩
  refine ⟨q, ok, fun r hr => funext fun j => ?_⟩
  obtain ⟨d, h, sel⟩ := p.realizes {q j}
  have eq := m.unique_set (hr d h _ sel) (ok d h _ sel)
  exact show j ∈ r ⁻¹' {q j} from eq.symm ▸ (show j ∈ q ⁻¹' {q j} from rfl)

end EditAction
end Rati.Physics
