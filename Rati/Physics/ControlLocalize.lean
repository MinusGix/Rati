/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlFactors

/-!
# Splitting a response menu along observational distinctions

Allow an independent choice of response for each fiber of a label.
The new conflict hypergraph is exactly the old one after deleting
edges crossing fibers. In particular a newly available distinction
may separate responses even inside one label class.
-/

@[expose] public section

namespace Rati.Physics.ControlFactors

variable {I Q : Type} {V : I → Type} (R : Set ((i : I) → V i)) (q : I → Q)

/-- All responses whose restriction to each cell is available. -/
def localize : Set ((i : I) → V i) :=
  {x | ∀ a, Fits R x {i | q i = a}}

theorem localize_iff (x : (i : I) → V i) :
    x ∈ localize R q ↔ ∃ f : Q → (i : I) → V i, (∀ a, f a ∈ R) ∧
      ∀ i, f (q i) i = x i := by
  constructor
  · intro h
    choose f ok same using fun a => (show Fits R x _ from h a)
    exact ⟨f, ok, fun i => same _ i rfl⟩
  · rintro ⟨f, ok, same⟩ a
    refine ⟨f a, ok a, fun i hi => ?_⟩
    rw [← (show q i = a from hi), same]

theorem localize_contains : R ⊆ localize R q :=
  fun x hx _ => ⟨x, hx, fun _ _ => rfl⟩

theorem fits_localize (x : (i : I) → V i) (D : Set I) :
    Fits (localize R q) x D ↔ ∀ a, Fits R x (D ∩ {i | q i = a}) := by
  constructor
  · rintro ⟨y, ok, agree⟩ a
    obtain ⟨z, hz, same⟩ := ok a
    exact ⟨z, hz, fun i hi => (same _ hi.2).trans (agree _ hi.1)⟩
  · intro h
    choose f ok same using fun a => (show Fits R x _ from h a)
    exact ⟨fun i => f (q i) i, (localize_iff ..).mpr ⟨f, ok, fun _ => rfl⟩,
      fun i hi => same _ i ⟨hi, rfl⟩⟩

theorem localize_localize {U : Type} (p : I → U) :
    localize (localize R q) p = localize R (fun i => (p i, q i)) := by
  ext x
  simp only [localize, Set.mem_ofPred_eq, Prod.forall, Prod.mk.injEq]
  exact forall_congr' fun a => fits_localize R q x {i | p i = a}

theorem localize_eq_iff (fin : FiniteCharacter R) (live : R.Nonempty) :
    localize R q = R ↔ ∀ i j, j ∈ block R i → q i = q j := by
  rw [← selects_iff fin live]
  constructor
  · intro eq f ok
    rw [← eq]
    exact (localize_iff ..).mpr ⟨f, ok, fun _ => rfl⟩
  · intro sel
    refine Set.Subset.antisymm ?_ (localize_contains ..)
    intro x hx
    obtain ⟨f, ok, e⟩ := (localize_iff ..).mp hx
    exact (funext e : (fun i => f (q i) i) = x) ▸ sel f ok

theorem localize_finiteCharacter (fin : FiniteCharacter R) : FiniteCharacter (localize R q) := by
  intro x D bad
  rw [fits_localize] at bad
  push Not at bad
  obtain ⟨a, fail⟩ := bad
  obtain ⟨T, sub, missing⟩ := fin _ _ fail
  refine ⟨T, sub.trans Set.inter_subset_left, fun yes => missing ?_⟩
  exact ((fits_localize ..).mp yes a).restrict fun _ hi => ⟨hi, (sub hi).2⟩

/-- The entire conflict has to survive within one observation cell.
Deleting only the links whose own two endpoints have different labels
can give too few independent components. -/
theorem conflict_localize (x : (i : I) → V i) (U : Finset I) :
    Conflict (localize R q) x U ↔ Conflict R x U ∧ ∃ a, ∀ i ∈ U, q i = a := by
  classical
  have exactOn (T : Finset I) (a : Q) (same : ∀ i ∈ T, q i = a) :
      Fits (localize R q) x ↑T ↔ Fits R x ↑T := by
    rw [fits_localize]
    exact ⟨fun h => (h a).restrict fun i hi => ⟨hi, same i hi⟩,
      fun h _ => h.restrict Set.inter_subset_left⟩
  constructor
  · rintro ⟨missing, minimal⟩
    rw [fits_localize] at missing
    push Not at missing
    obtain ⟨a, fail⟩ := missing
    have same (i) (hi : i ∈ U) : q i = a := by
      by_contra ne
      apply fail
      apply ((fits_localize ..).mp (minimal _ (Finset.erase_ssubset hi)) a).restrict
      intro k hk
      exact ⟨Finset.mem_erase.mpr ⟨fun e => ne (e ▸ (show q k = a from hk.2)), hk.1⟩, hk.2⟩
    exact ⟨⟨fun ok => fail (ok.restrict Set.inter_subset_left), fun T lt =>
      (exactOn T a (fun i hi => same i (lt.1 hi))).mp (minimal T lt)⟩, a, same⟩
  · rintro ⟨⟨bad, good⟩, a, same⟩
    exact ⟨mt (exactOn U a same).mp bad, fun T lt =>
      (exactOn T a (fun i hi => same i (lt.1 hi))).mpr (good T lt)⟩

/-- The independent coordinates after learning q. -/
theorem block_localize (i j : I) :
    j ∈ block (localize R q) i ↔ Relation.EqvGen
      (fun k l => ∃ x U, (Conflict R x U ∧ ∃ a, ∀ t ∈ U, q t = a) ∧ k ∈ U ∧ l ∈ U) i j := by
  change Relation.EqvGen (Linked (localize R q)) i j ↔ _
  have h : Linked (localize R q) = fun k l => ∃ x U,
      (Conflict R x U ∧ ∃ a, ∀ t ∈ U, q t = a) ∧ k ∈ U ∧ l ∈ U := by
    funext k l
    simp only [Linked, conflict_localize]
  rw [h]

end Rati.Physics.ControlFactors
