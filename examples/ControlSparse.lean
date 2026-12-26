/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.ControlCuts

/-!
# Two independent failures of infinite assembly

Both bit arrays admit every binary split, and all valid splits arise this
way. In the first, only finitely many bits of a state can be set. In the
second, only finitely many bits may be inverted by a single command.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Sparse

open ControlFactors

private theorem blind {S A : Type} (P : Plant S Unit A) (p : Plan Unit A 1) :
    ∃ a, ∀ s, p.run P s = P.advance s a := by
  cases p with
  | step send next =>
    refine ⟨send (), fun s => ?_⟩
    have vu : P.sense s = () := Subsingleton.elim _ _
    rw [Plan.run, vu]
    cases next ()
    rfl

private theorem supported {I X : Type} {x y : I → X} (R : X → Prop) (B : Set I)
    (hx : {i | R (x i)}.Finite) (hy : {i | R (y i)}.Finite) :
    {i | R (splice B x y i)}.Finite := by
  refine (hx.union hy).subset fun i hi => ?_
  change R (splice B x y i) at hi
  by_cases inside : i ∈ B
  · exact .inl (by rwa [splice_inside inside] at hi)
  · exact .inr (by rwa [splice_outside inside] at hi)

namespace States

abbrev Store (I : Type) := {s : I → Bool // {i | s i = true}.Finite}

def plant (I : Type) : Plant (Store I) Unit (I → Bool) where
  sense _ := ()
  advance s a := ⟨fun i => s.val i && a i, s.property.subset fun _ hi =>
    (Bool.and_eq_true_iff.mp hi).1⟩

variable (I : Type)

def bit (i : I) (s : Store I) := s.val i

def empty : Store I := ⟨fun _ => false, by simp⟩

open scoped Classical in
noncomputable def single (i : I) : Store I :=
  ⟨fun j => decide (j = i), (Set.finite_singleton i).subset fun _ h => of_decide_eq_true h⟩

theorem common : (plant I).CommonCoordinates := by
  have skip : (plant I).Implements 1 id :=
    ⟨Plan.finish (fun _ => true) [], funext fun s =>
      Subtype.ext (funext fun i => Bool.and_true (s.val i))⟩
  have clear : (plant I).Implements 1 (fun _ => empty I) :=
    ⟨Plan.finish (fun _ => false) [], funext fun s =>
      Subtype.ext (funext fun i => Bool.and_false (s.val i))⟩
  exact (plant I).common_of_synchronizing (Plant.Decomposition.synchronizing_of_reset skip clear)

theorem cuts : (plant I).CutView (V := fun _ => Bool) (bit I) := by
  classical
  refine (plant I).cutView_of_bits _ (fun _ _ h => Subtype.ext h)
    (fun i => ⟨empty I, single I i, by simp [bit, empty, single]⟩) (fun B => ?_) (common I)
  have localState (D : Set I) :
      (plant I).Autonomous (sameOn (V := fun _ => Bool) (bit I) D) := by
    rw [Plant.autonomous_iff]
    exact ⟨fun s t eq a i hi => congrArg (fun x => x && a i) (eq i hi), fun _ _ _ _ => rfl⟩
  rw [Plant.parallel_iff_uniform]
  refine ⟨?_, fun a b => ⟨splice B a b, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩,
    localState _, localState _⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨⟨splice B s.val t.val, supported (· = true) B s.property t.property⟩, rfl⟩
  · simp [bit, plant, hi]
  · simp [bit, plant, show i ∉ B from hi]

/-- Every tuple of erasures at a given deadline can be done together. -/
theorem controls (n : ℕ) : (plant I).CombinesAt (V := fun _ => Bool) (bit I) n := by
  suffices one : (plant I).CombinesAt (V := fun _ => Bool) (bit I) 1 from
    one.all (cuts I).autonomous n
  intro p
  choose a eq using fun i => blind (plant I) (p i)
  refine ⟨Plan.finish (fun i => a i i) [], fun i => funext fun s => ?_⟩
  change (s.val i && a i i) = bit I i ((p i).run (plant I) s)
  rw [eq]
  rfl

theorem no_product [Infinite I] : ¬ (plant I).HasProduct := by
  classical
  intro full
  obtain ⟨s, eq⟩ := ((cuts I).product_iff.mp full).1 (single I)
  have all : (Set.univ : Set I) ⊆ {i | s.val i = true} :=
    fun i _ => by simpa [bit, single] using eq i
  exact Set.infinite_univ (s.property.subset all)

end States

namespace Commands

/-- Set, clear or wait at any sites, but invert only a finite set. -/
abbrev Move (I : Type) := {a : I → Bool → Bool //
  {i | a i false = true ∧ a i true = false}.Finite}

def plant (I : Type) : Plant (I → Bool) Unit (Move I) :=
  ⟨fun _ => (), fun s a i => a.val i (s i)⟩

variable (I : Type)

def bit (i : I) (s : I → Bool) := s i

def write (x : I → Bool) : Move I :=
  ⟨fun i _ => x i, Set.finite_empty.subset fun _ h => Bool.noConfusion (h.1.symm.trans h.2)⟩

def idle : Move I := ⟨fun _ => id, by simp⟩

open scoped Classical in
noncomputable def invert (i : I) : Move I :=
  ⟨fun j b => if j = i then !b else b, (Set.finite_singleton i).subset fun j h => by
    by_contra n
    simp [show j ≠ i from n] at h⟩

theorem reset : (plant I).Resettable := fun x => ⟨1, Plan.finish (write I x) [], rfl⟩

theorem wait : (plant I).Implements 1 id := ⟨Plan.finish (idle I) [], rfl⟩

theorem cuts : (plant I).CutView (V := fun _ => Bool) (bit I) := by
  refine (plant I).cutView_of_bits _ (fun _ _ h => h)
    (fun i => ⟨fun _ => false, fun _ => true, Bool.false_ne_true⟩) (fun B => ?_)
    ((plant I).common_of_preparable ((reset I).preparable (wait I)))
  have localState (D : Set I) :
      (plant I).Autonomous (sameOn (V := fun _ => Bool) (bit I) D) := by
    rw [Plant.autonomous_iff]
    exact ⟨fun s t eq a i hi => congrArg (a.val i) (eq i hi), fun _ _ _ _ => rfl⟩
  rw [Plant.parallel_iff_uniform]
  refine ⟨?_, ?_, localState _, localState _⟩
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨splice B s t, rfl⟩
  · intro a b
    refine ⟨⟨splice B a.val b.val, supported (fun f : Bool → Bool =>
      f false = true ∧ f true = false)
      B a.property b.property⟩, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · simp [bit, plant, hi]
    · simp [bit, plant, show i ∉ B from hi]

theorem states : Combines (V := fun _ => Bool) (bit I) :=
  fun pick => ⟨fun i => pick i i, fun _ => rfl⟩

/-- Even one tick of unconstrained resetting and waiting does not
guarantee unrestricted recombination of other one-tick transformations. -/
theorem no_product [Infinite I] : ¬ (plant I).HasProduct := by
  classical
  intro full
  obtain ⟨p, eq⟩ := ((cuts I).product_iff.mp full).2 (fun i => Plan.finish (invert I i) [])
  obtain ⟨a, h⟩ := blind (plant I) p
  have forced (i : I) (b : Bool) : a.val i b = !b := by
    have k := congrFun (eq i) (fun _ => b)
    simp only [Plan.run_finish, List.foldl_nil, h] at k
    simpa [bit, plant, invert] using k
  apply Set.infinite_univ (α := I)
  exact a.property.subset fun i _ => ⟨forced i false, forced i true⟩

/-- These same bit coordinates classify every maximum-time product. -/
theorem all_splits (L R : Set (plant I).Effect) :
    (plant I).cost.MaxSplit L R ↔ ∃! B : Set I,
      (plant I).fixing (V := fun _ => Bool) (bit I) Bᶜ = L ∧
      (plant I).fixing (V := fun _ => Bool) (bit I) B = R :=
  (cuts I).maxSplit_iff (reset I) (wait I) L R

end Commands
end Rati.Physics.Embedded.Sparse
