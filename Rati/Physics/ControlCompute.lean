/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlCheck
public import Rati.Physics.ControlIntrinsic
public import Mathlib.Data.Fintype.Pi

/-!
# Computing intrinsic components without named coordinates

For a finite state space it suffices to enumerate pairs of unary retractions
fixing any reference state. Their joint values must identify the state and
pass the parallel-cut test. The resulting binary operations are independent
of the reference state. Test interchange and minimality on those operations.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A : Type} [Fintype S] [DecidableEq S]

namespace Compute

abbrev Pair (S : Type) := (S → S) × (S → S)

def coordinates (p : Pair S) (i : Bool) := if i then p.2 else p.1

def FitsPair (p : Pair S) (x y z : S) : Prop := p.1 z = p.1 x ∧ p.2 z = p.2 y

@[instance_reducible] def matchDec (p : Pair S) (x y : S) : DecidablePred (FitsPair p x y) :=
  fun z => inferInstanceAs (Decidable (p.1 z = p.1 x ∧ p.2 z = p.2 y))

attribute [local instance] matchDec

/-- Use the unique state with the requested projections. The fallback
only applies to pairs which fail the test for being a product. -/
def pick (p : Pair S) (x y : S) : S :=
  let ok := FitsPair p x y
  if h : ∃ z, ok z ∧ ∀ w, ok w → w = z then
    Finset.choose ok Finset.univ (by simpa [ExistsUnique] using h)
  else x

/-- A built lookup table. Returning a record keeps construction
separate from application after compilation. -/
@[ext] structure Saved (S T : Type) where
  read : S → T
  size : ℕ

/-- Build the tail before closing over it. -/
@[noinline] def entry {T : Type} (i : S) (v : T) (tail : Saved S T) : Saved S T :=
  ⟨fun j => if j = i then v else tail.read j, tail.size + 1⟩

/-- Precompute a finite function as nested tests. The order of tests
is immaterial, including when an input appears more than once. -/
@[noinline] def store {T : Type} (f : S → T) : List S → Saved S T
  | [] => ⟨f, 0⟩
  | i :: rest => entry i (f i) (store f rest)

omit [Fintype S] in
theorem store_eq {T : Type} (f : S → T) (xs : List S) :
    store f xs = ⟨f, xs.length⟩ := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [store, entry, ih, List.length_cons]
    refine Saved.ext (funext fun j => ?_) rfl
    by_cases eq : j = i <;> simp [eq]

/-- Enumerate the domain once, before testing the interchange identities. -/
def tabulate {T : Type} (f : S → T) : Saved S T :=
  Quot.lift (store f) (fun a b h => by
    rw [store_eq, store_eq, (show a.Perm b from h).length_eq])
    (Finset.univ : Finset S).val

theorem tabulate_eq {T : Type} (f : S → T) : (tabulate f).read = f := by
  unfold tabulate
  generalize (Finset.univ : Finset S).val = xs
  exact Quot.inductionOn xs (fun l => congrArg Saved.read (store_eq f l))

@[noinline] def flatten (rows : Saved S (Saved S S)) : Saved S (S → S) :=
  ⟨fun x => (rows.read x).read, rows.size⟩

@[noinline] def cache (d : S → S → S) : Saved S (S → S) :=
  flatten (tabulate fun x => tabulate (d x))

theorem cache_eq (d : S → S → S) : (cache d).read = d := by
  simp only [cache, flatten, tabulate_eq]

def projections (base : S) : Finset (S → S) :=
  Finset.univ.filter fun f => f base = base ∧ ∀ x, f (f x) = f x

def table (p : Pair S) : Finset (S → S → S) := {(cache (pick p)).read}

theorem table_eq (p : Pair S) : table p = {pick p} := by
  rw [table, cache_eq]

theorem pick_eq (p : Pair S) (x y z : S) (hz : FitsPair p x y z)
    (unique : ∀ w, FitsPair p x y w → w = z) : pick p x y = z := by
  unfold pick
  dsimp only
  split
  · exact unique _ (Finset.choose_property _ _ _)
  · rename_i missing
    exact (missing ⟨z, hz, unique⟩).elim

variable (P : Plant S O A) [DecidableEq O] [Fintype A]

def passes (p : Pair S) : Bool :=
  decide (Function.Injective (fun s => (p.1 s, p.2 s))) &&
    P.checkCut (V := fun _ => S) (coordinates p) {false}

private theorem checks (p : Pair S) :
    passes P p = true ↔ Function.Injective (fun s => (p.1 s, p.2 s)) ∧
    P.Parallel (V := fun _ => S) (coordinates p) {false} := by
  simp [passes, checkCut_iff]

omit [Fintype S] [DecidableEq S] [DecidableEq O] [Fintype A] in
private theorem faithful {p : Pair S} (h : Function.Injective (fun s => (p.1 s, p.2 s))) :
    Function.Injective (fun s i => coordinates p i s) :=
  fun _ _ eq => h (Prod.ext (congrFun eq false) (congrFun eq true))

theorem sound (p : Pair S) (ok : passes P p = true) :
    ∃ d : P.Decomposition, d.pick = pick p := by
  obtain ⟨inj, h⟩ := (checks P p).mp ok
  obtain ⟨d, side, _⟩ := (P.parallel_iff_decomposition (faithful inj) _).mp h
  refine ⟨d, funext fun x => funext fun y => Eq.symm ?_⟩
  have m : FitsPair p x y (d.pick x y) := ⟨(side x y).1 false rfl, (side x y).2 true (by simp)⟩
  exact pick_eq p x y _ m (fun _ hw => inj
    (Prod.ext (hw.1.trans m.1.symm) (hw.2.trans m.2.symm)))

theorem complete (d : P.Decomposition) (base : S) :
    ∃ p ∈ projections base ×ˢ projections base, passes P p = true ∧ pick p = d.pick := by
  let p : Pair S := (fun s => d.pick s base, d.pick base)
  have first : p.1 ∈ projections base := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, d.diag base, fun _ => d.left_pick ..⟩
  have second : p.2 ∈ projections base := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, d.diag base, fun _ => d.right_pick ..⟩
  have inj : Function.Injective (fun s => (p.1 s, p.2 s)) := by
    intro x y eq
    have e := congrArg (fun v => d.pick v.1 v.2) eq
    simpa only [p, d.rect, d.diag] using e
  have side : d.On (V := fun _ => S) (coordinates p) {false} := by
    intro x y
    constructor
    · rintro i (rfl : i = false)
      exact d.left_pick ..
    · intro i hi
      cases i
      · exact (hi rfl).elim
      · exact d.right_pick ..
  refine ⟨p, Finset.mem_product.mpr ⟨first, second⟩,
    (checks P p).mpr ⟨inj, side.parallel (faithful inj)⟩, ?_⟩
  funext x y
  have m : FitsPair p x y (d.pick x y) := ⟨d.left_pick .., d.right_pick ..⟩
  exact pick_eq p x y _ m (fun _ hw => inj
    (Prod.ext (hw.1.trans m.1.symm) (hw.2.trans m.2.symm)))

-- Keep this generic so Lean uses the supplied finset, rather than
-- enumerating *all* functions of type S → S → S to check a bounded quantifier.
def every {T : Type} (xs : Finset T) (p : T → Prop) [DecidablePred p] : Bool :=
  decide (∀ t ∈ xs, p t)

theorem every_iff {T : Type} (xs : Finset T) (p : T → Prop) [DecidablePred p] :
    every xs p = true ↔ ∀ t ∈ xs, p t := by simp [every]

def testCentral (all : Finset (S → S → S)) : Finset (S → S → S) :=
  all.filter fun d => every all fun e =>
    ∀ x y z w, d (e x y) (e z w) = e (d x z) (d y w)

def atoms (center : Finset (S → S → S)) : Finset (S → S → S) :=
  let zero : S → S → S := fun _ y => y
  center.filter fun d => d ≠ zero ∧
    every center (fun f => (∀ x y, d x y = y → f x y = y) → f = zero ∨ f = d) = true

omit [DecidableEq O] [Fintype A] in
theorem mem_atoms {P : Plant S O A} {center : Finset (S → S → S)}
    (correct : ∀ f, f ∈ center ↔ ∃ d : P.Center, d.split.pick = f) (op : S → S → S) :
    op ∈ atoms center ↔ ∃ a : P.Factor, P.coordinate a = op := by
  have inj {d f : P.Center} : d.split.pick = f.split.pick ↔ d = f :=
    ⟨fun eq => Center.ext fun x y => congrFun (congrFun eq x) y, fun h => h ▸ rfl⟩
  simp only [atoms, Finset.mem_filter, every_iff, correct]
  constructor
  · rintro ⟨⟨d, rfl⟩, ne, minimal⟩
    refine ⟨⟨d, fun h => ne (inj.mpr (show d = ⊥ from h)), fun f lt => ?_⟩, rfl⟩
    have h := (Center.le_iff ..).mp lt.le
    simp only [Decomposition.left_iff] at h
    exact inj.mp ((minimal _ ⟨f, rfl⟩ h).resolve_right (mt inj.mp lt.ne))
  · rintro ⟨a, rfl⟩
    refine ⟨⟨a.val, rfl⟩, fun h => a.property.ne_bot (inj.mp h), ?_⟩
    rintro _ ⟨d, rfl⟩ le
    have sub : d ≤ a.val := by
      rw [Center.le_iff]
      simp only [Decomposition.left_iff]
      exact le
    exact ((a.property.le_iff).mp sub).imp inj.mpr inj.mpr

end Compute

open Compute

variable (P : Plant S O A) [DecidableEq O] [Fintype A] (base : S)

/-- Enumerate the physical binary replacement operations. -/
def decompositions : Finset (S → S → S) :=
  let fs := projections base
  ((fs ×ˢ fs).filter (fun p => passes P p = true)).biUnion table

theorem mem_decompositions (op : S → S → S) :
    op ∈ P.decompositions base ↔ ∃ d : P.Decomposition, d.pick = op := by
  simp only [decompositions, Finset.mem_biUnion, Finset.mem_filter, table_eq,
    Finset.mem_singleton]
  constructor
  · rintro ⟨p, ⟨_, good⟩, rfl⟩
    exact sound P p good
  · rintro ⟨d, rfl⟩
    obtain ⟨p, mem, good, eq⟩ := complete P d base
    exact ⟨p, ⟨mem, good⟩, eq.symm⟩

def centralOps : Finset (S → S → S) :=
  testCentral (P.decompositions base)

theorem mem_centralOps (op : S → S → S) :
    op ∈ P.centralOps base ↔ ∃ d : P.Center, d.split.pick = op := by
  simp only [centralOps, testCentral, Finset.mem_filter, every_iff, mem_decompositions]
  constructor
  · rintro ⟨⟨d, rfl⟩, all⟩
    exact ⟨⟨d, fun e => all _ ⟨e, rfl⟩⟩, rfl⟩
  · rintro ⟨d, rfl⟩
    refine ⟨⟨d.split, rfl⟩, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact d.central e

def hasCommon : Bool := decide (P.centralOps base = P.decompositions base)

theorem hasCommon_iff : P.hasCommon base = true ↔ P.CommonCoordinates := by
  rw [hasCommon, decide_eq_true_eq, commonCoordinates_iff]
  constructor
  · intro eq d
    have mem := (P.mem_decompositions base _).mpr ⟨d, rfl⟩
    rw [← eq, mem_centralOps] at mem
    obtain ⟨e, same⟩ := mem
    have h : e.split = d := Decomposition.ext fun x y => congrFun (congrFun same x) y
    exact h ▸ e.central
  · intro compat
    ext op
    rw [mem_centralOps, mem_decompositions]
    exact ⟨fun ⟨d, h⟩ => ⟨d.split, h⟩, fun ⟨d, h⟩ => ⟨⟨d, compat d⟩, h⟩⟩

/-- The elementary central operations. Each one replaces just one canonical
component and keeps every other component in the second state unchanged. -/
def factorOps : Finset (S → S → S) :=
  atoms (P.centralOps base)

theorem mem_factorOps (op : S → S → S) :
    op ∈ P.factorOps base ↔ ∃ a : P.Factor, P.coordinate a = op :=
  mem_atoms (P.mem_centralOps base) op

theorem factors_independent_of_base (s : S) : P.factorOps base = P.factorOps s := by
  ext op
  rw [mem_factorOps, mem_factorOps]

end Rati.Physics.Embedded.Plant
