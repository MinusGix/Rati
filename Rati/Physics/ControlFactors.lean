/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation

/-!
# Decomposing a family of attainable responses

A coordinate can be a physical site, a context, or a particular output
in a particular context. An independent cut permits splicing any two
attainable responses across it. Minimal impossible partial responses force
coordinates to stay together. When impossibility has finite witnesses these
are all the constraints on cuts, even with infinitely many coordinates.
-/

@[expose] public section

namespace Rati.Physics.ControlFactors

variable {I : Type} {V : I → Type}
variable {R : Set ((i : I) → V i)} {x y : (i : I) → V i}
variable {D B : Set I} {U : Finset I} {i j : I}

/-- A single attainable response matches all the demands in D. -/
def Fits (R : Set ((i : I) → V i)) (x : (i : I) → V i) (D : Set I) : Prop :=
  ∃ y ∈ R, ∀ i ∈ D, y i = x i

theorem Fits.restrict (h : Fits R x D) (sub : B ⊆ D) : Fits R x B := by
  obtain ⟨z, hz, agree⟩ := h
  exact ⟨z, hz, fun k hk => agree k (sub hk)⟩

theorem fits_univ : Fits R x Set.univ ↔ x ∈ R := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact (funext fun k => h k (Set.mem_univ k)) ▸ hy
  · exact fun h => ⟨x, h, fun _ _ => rfl⟩

/-- Infeasibility, including away from the full domain, has a finite witness. -/
def FiniteCharacter (R : Set ((i : I) → V i)) : Prop :=
  ∀ x D, ¬ Fits R x D → ∃ U : Finset I, ↑U ⊆ D ∧ ¬ Fits R x ↑U

theorem finiteCharacter_of_finite [Finite I] (R : Set ((i : I) → V i)) :
    FiniteCharacter R := by
  intro x D bad
  exact ⟨D.toFinite.toFinset, by simp, by simpa⟩

/-- All proper subrequests are attainable. The witnesses to their attainability
need not be the same program. -/
def Conflict (R : Set ((i : I) → V i)) (x : (i : I) → V i) (U : Finset I) : Prop :=
  ¬ Fits R x ↑U ∧ ∀ T ⊂ U, Fits R x ↑T

theorem Conflict.nonempty (h : Conflict R x U) (live : R.Nonempty) : U.Nonempty := by
  obtain ⟨p, hp⟩ := live
  by_contra! hu
  exact h.1 ⟨p, hp, by simp [hu]⟩

theorem minimal_conflict (bad : ¬ Fits R x ↑U) : ∃ T ⊆ U, Conflict R x T := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases ok : ∀ T ⊂ U, Fits R x ↑T
    · exact ⟨U, Finset.Subset.refl _, bad, ok⟩
    push Not at ok
    obtain ⟨T, lt, reject⟩ := ok
    obtain ⟨W, sub, minimal⟩ := ih T lt reject
    exact ⟨W, sub.trans lt.1, minimal⟩

theorem FiniteCharacter.conflict (fin : FiniteCharacter R) (bad : ¬ Fits R x D) :
    ∃ U : Finset I, ↑U ⊆ D ∧ Conflict R x U := by
  obtain ⟨T, sub, reject⟩ := fin x D bad
  obtain ⟨W, smaller, minimal⟩ := minimal_conflict reject
  exact ⟨W, (Finset.coe_subset.mpr smaller).trans sub, minimal⟩

open scoped Classical in
noncomputable def splice (B : Set I) (x y : (i : I) → V i) (i : I) : V i :=
  if i ∈ B then x i else y i

@[simp] theorem splice_inside (hi : i ∈ B) : splice B x y i = x i := by simp [splice, hi]

@[simp] theorem splice_outside (hi : i ∉ B) : splice B x y i = y i := by simp [splice, hi]

/-- Preserve the first result on B and the second everywhere else. -/
def Cut (R : Set ((i : I) → V i)) (B : Set I) : Prop :=
  ∀ x ∈ R, ∀ y ∈ R, splice B x y ∈ R

/-- Co-occurrence in a minimal impossible request. A single conflict can
involve many coordinates even when every pair of requests is attainable. -/
def Linked (R : Set ((i : I) → V i)) (i j : I) : Prop :=
  ∃ x U, Conflict R x U ∧ i ∈ U ∧ j ∈ U

/-- Components are connected components of the conflict hypergraph. -/
def blocks (R : Set ((i : I) → V i)) : Setoid I :=
  ⟨Relation.EqvGen (Linked R), Relation.EqvGen.is_equivalence _⟩

def block (R : Set ((i : I) → V i)) (i : I) : Set I := {j | (blocks R).r i j}

theorem same_block (h : Linked R i j) : j ∈ block R i :=
  Relation.EqvGen.rel _ _ h

theorem Cut.compl (h : Cut R B) : Cut R Bᶜ := by
  intro p hp q hq
  have e : splice Bᶜ p q = splice B q p := by
    funext k
    by_cases hk : k ∈ B <;> simp [splice, hk]
  rw [e]
  exact h q hq p hp

private theorem Cut.follow (h : Cut R B) (edge : Linked R i j) (hi : i ∈ B) : j ∈ B := by
  classical
  obtain ⟨p, U, conflict, iu, ju⟩ := edge
  by_contra hj
  obtain ⟨x, hx, left⟩ := conflict.2 _ (Finset.erase_ssubset ju)
  obtain ⟨y, hy, right⟩ := conflict.2 _ (Finset.erase_ssubset iu)
  refine conflict.1 ⟨_, h x hx y hy, fun k hk => ?_⟩
  by_cases mem : k ∈ B
  · rw [splice_inside mem]
    exact left k (Finset.mem_erase.mpr ⟨fun eq => hj (eq ▸ mem), hk⟩)
  · rw [splice_outside mem]
    exact right k (Finset.mem_erase.mpr ⟨fun eq => mem (eq ▸ hi), hk⟩)

theorem Cut.together (h : Cut R B) (path : j ∈ block R i) : i ∈ B ↔ j ∈ B := by
  change Relation.EqvGen (Linked R) i j at path
  induction path with
  | rel _ _ edge => exact ⟨h.follow edge, fun hj => by
      by_contra hi
      exact h.compl.follow edge hi hj⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hg hk => exact hg.trans hk

/-- Every independent cut, and no other subset, is a union of blocks. -/
theorem cut_iff (fin : FiniteCharacter R) (B : Set I) :
    Cut R B ↔ ∀ i ∈ B, block R i ⊆ B := by
  refine ⟨fun h _ hi _ path => (h.together path).mp hi, fun closed p hp q hq => ?_⟩
  by_contra bad
  obtain ⟨U, _, conflict⟩ := fin.conflict (mt fits_univ.mp bad)
  apply conflict.1
  by_cases inside : ∃ k ∈ U, k ∈ B
  · obtain ⟨k, hk, kb⟩ := inside
    refine ⟨p, hp, fun l hl => ?_⟩
    exact (splice_inside (closed k kb (same_block ⟨_, _, conflict, hk, hl⟩))).symm
  · exact ⟨q, hq, fun l hl => (splice_outside (fun hb => inside ⟨l, hl, hb⟩)).symm⟩

theorem cut_iff_linked (fin : FiniteCharacter R) (B : Set I) :
    Cut R B ↔ ∀ i j, Linked R i j → (i ∈ B ↔ j ∈ B) := by
  refine ⟨fun h _ _ link => h.together (same_block link), fun h => (cut_iff fin B).mpr ?_⟩
  intro i hi j path
  change Relation.EqvGen (Linked R) i j at path
  suffices i ∈ B ↔ j ∈ B from this.mp hi
  clear hi
  induction path with
  | rel _ _ edge => exact h _ _ edge
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ l r => exact l.trans r

theorem cut_block (fin : FiniteCharacter R) (i : I) : Cut R (block R i) :=
  (cut_iff fin _).mpr fun _ path _ more => (blocks R).trans path more

/-- The partition is intrinsic to the allowable substitutions. -/
theorem block_iff (fin : FiniteCharacter R) :
    j ∈ block R i ↔ ∀ B, Cut R B → (i ∈ B ↔ j ∈ B) :=
  ⟨fun path _ h => h.together path, fun h =>
    (h _ (cut_block fin i)).mp ((blocks R).refl i)⟩

/-- Full product reconstruction, including arbitrary simultaneous choices
in infinitely many different blocks. -/
theorem mem_iff_blocks (fin : FiniteCharacter R) (live : R.Nonempty) (x : (i : I) → V i) :
    x ∈ R ↔ ∀ i, Fits R x (block R i) := by
  refine ⟨fun hx _ => ⟨_, hx, fun _ _ => rfl⟩, fun localFit => ?_⟩
  by_contra bad
  obtain ⟨U, _, conflict⟩ := fin.conflict (mt fits_univ.mp bad)
  obtain ⟨i, hi⟩ := conflict.nonempty live
  exact conflict.1 ((localFit i).restrict fun _ hj => same_block ⟨_, _, conflict, hi, hj⟩)

/-- A request q need not be visible. For each assignment of attainable
responses to requests, can one response behave as assigned in every case? -/
def Selects (R : Set ((i : I) → V i)) {Q : Type} (q : I → Q) : Prop :=
  ∀ f : Q → (i : I) → V i, (∀ a, f a ∈ R) → (fun i => f (q i) i) ∈ R

/-- Arbitrary contingent selection is possible exactly for requests that
never separate two coordinates of a component. -/
theorem selects_iff (fin : FiniteCharacter R) (live : R.Nonempty) {Q : Type} (q : I → Q) :
    Selects R q ↔ ∀ i j, j ∈ block R i → q i = q j := by
  classical
  constructor
  · intro h i j path
    have cut : Cut R {k | q k = q i} := by
      intro p hp r hr
      let f (a : Q) := if a = q i then p else r
      have ok (a : Q) : f a ∈ R := by unfold f; split <;> assumption
      have eq : splice {k | q k = q i} p r = fun k => f (q k) k := by
        funext k
        by_cases e : q k = q i <;> simp [f, splice, e]
      rw [eq]
      exact h f ok
    exact ((cut.together path).mp rfl).symm
  · intro same f hf
    apply (mem_iff_blocks fin live _).mpr
    intro i
    exact ⟨f (q i), hf _, fun j hj => by rw [same i j hj]⟩

/-- When every singleton can be replaced, the entire relation is
determined by its unary projections. -/
theorem mem_iff_singletons (fin : FiniteCharacter R) (live : R.Nonempty)
    (single : ∀ i, Cut R {i}) (x : (i : I) → V i) :
    x ∈ R ↔ ∀ i, ∃ y ∈ R, y i = x i := by
  refine ⟨fun hx i => ⟨x, hx, rfl⟩, fun localFit => (mem_iff_blocks fin live x).mpr ?_⟩
  intro i
  obtain ⟨y, hy, eq⟩ := localFit i
  refine ⟨y, hy, fun j hj => ?_⟩
  have h : j = i := ((single i).together hj).mp rfl
  exact h.symm ▸ eq

end Rati.Physics.ControlFactors
