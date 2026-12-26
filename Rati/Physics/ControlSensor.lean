/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlInterface
public import Rati.Physics.ControlWidth

/-!
# Which sensors are possible for a bounded actuator alphabet?

On a proposed observation cell the register update has to agree. Distinct
actuator responses restricted to that cell must fit in the available
command alphabet. The plant itself knows its full state, so the same command
label can be reused differently on disjoint cells.

The coarsest sensor exists exactly when each state can be grouped with
all the states it could individually be grouped with.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

open ControlFactors

variable {M S O A : Type} (F : ClosedSystem M S)

/-- A local state induces a whole response on the proposed observation cell. -/
def response (D : Set S) (m : M) (s : D) : S := F.act s.val m

/-- Hiding all distinctions within D must be compatible with every
next-register update and the proposed number of commands. -/
def Cell (A : Type) (D : Set S) : Prop :=
  (∀ s ∈ D, ∀ t ∈ D, F.signal s = F.signal t) ∧ Width A (F.response D)

theorem Cell.restrict {F : ClosedSystem M S} {D B : Set S}
    (h : F.Cell A D) (sub : B ⊆ D) : F.Cell A B := by
  refine ⟨fun s hs t ht => h.1 s (sub hs) t (sub ht), h.2.of_factors id ?_⟩
  intro a b eq
  exact funext fun s => congrFun eq ⟨s.val, sub s.property⟩

def Admits (A : Type) (sense : S → O) : Prop :=
  ∃ advance : S → A → S, F.Presents ⟨sense, advance⟩

variable (A : Type) (sense : S → O)

/-- A tight sensor/actuator tradeoff read directly from the closed step.
No search over plant transition functions or circuit tables is needed. -/
theorem admits_iff [Nonempty A] :
    F.Admits A sense ↔ ∀ o, F.Cell A {s | sense s = o} := by
  classical
  let D (o : O) := {s | sense s = o}
  constructor
  · rintro ⟨advance, c, h⟩ o
    refine ⟨fun _ a _ b => (Presents.observes ⟨c, h⟩) (a.trans b.symm), ?_⟩
    apply Width.of_cover (fun a (s : D o) => advance s.val a)
    refine fun m => ⟨(c m o).1, funext fun s => ?_⟩
    have eq : sense s.val = o := s.property
    exact (congrArg (fun z => advance s.val (c m z).1) eq.symm).trans (h.action m s.val)
  · intro fits
    let enc (o : O) : Set.range (F.response (D o)) ↪ A := Classical.choice (fits o).2
    have visible : Function.FactorsThrough F.signal sense :=
      fun s t eq => (fits (sense t)).1 s eq t rfl
    let _ : Nonempty (M → M) := ⟨id⟩
    obtain ⟨decode, eq⟩ := (Function.factorsThrough_iff _).mp visible
    let cmd (o : O) (m : M) := enc o (Set.rangeFactorization (F.response (D o)) m)
    let advance (s : S) (a : A) :=
      if h : ∃ m, cmd (sense s) m = a then F.act s h.choose else s
    refine ⟨advance, fun m o => (cmd o m, decode o m), fun m s => ?_⟩
    apply Prod.ext
    · exact congrFun (congrFun eq.symm s) m
    · change advance s (cmd (sense s) m) = F.act s m
      have hit : ∃ k, cmd (sense s) k = cmd (sense s) m := ⟨m, rfl⟩
      dsimp only [advance]
      rw [dite_eq_left hit]
      exact congrFun (congrArg Subtype.val ((enc _).injective hit.choose_spec)) ⟨s, rfl⟩

/-- The maximal candidates for cells of the coarsest sensor. These
neighborhoods may overlap without being equal, or fail to be cells. -/
def neighbors (s : S) : Set S := {t | F.Cell A {s, t}}

/-- Coarseness is measured on reached readings, up to mutual decoding. -/
def Coarsest (sense : S → O) : Prop :=
  F.Admits A sense ∧ ∀ (U : Type) (r : S → U), F.Admits A r → Function.FactorsThrough sense r

variable [Nonempty A]

theorem Admits.subset {F : ClosedSystem M S} {A : Type} [Nonempty A] {r : S → O}
    (h : F.Admits A r) (s : S) {t : S} (eq : r t = r s) : t ∈ F.neighbors A s :=
  ((F.admits_iff A r).mp h (r s)).restrict (Set.pair_subset_iff.mpr ⟨rfl, eq⟩)

private theorem collapse (D : Set S) (h : F.Cell A D)
    (single : ∀ s, F.Cell A {s}) :
    ∃ r : S → Option S, F.Admits A r ∧ ∀ s ∈ D, r s = none := by
  classical
  let r (s : S) := if s ∈ D then none else some s
  refine ⟨r, (F.admits_iff A _).mpr ?_, fun s hs => by simp [r, hs]⟩
  rintro (_ | s)
  · exact h.restrict fun x hx => by simpa [r] using hx
  · refine (single s).restrict fun x hx => ?_
    by_cases inside : x ∈ D
    · simp [r, inside] at hx
    · simpa [r, inside] using hx

theorem Coarsest.fibers {F : ClosedSystem M S} {A : Type} [Nonempty A] {r : S → O}
    (h : F.Coarsest A r) (s : S) : {t | r t = r s} = F.neighbors A s := by
  refine Set.Subset.antisymm (fun t ht => h.1.subset s ht) (fun t ht => ?_)
  have single (a) : F.Cell A {a} :=
    ((F.admits_iff A r).mp h.1 (r a)).restrict (Set.singleton_subset_iff.mpr rfl)
  obtain ⟨u, good, erase⟩ := F.collapse A {s, t} ht single
  exact h.2 _ u good ((erase t (by simp)).trans (erase s (by simp)).symm)

/-- Both nontransitive pairwise compatibility and a higher-arity
obstruction inside one compatibility class can prevent a coarsest sensor. -/
theorem coarsest_iff :
    (∃ (O : Type) (r : S → O), F.Coarsest A r) ↔
      ∀ s, F.Cell A (insert s (F.neighbors A s)) := by
  constructor
  · rintro ⟨_, r, h⟩ s
    rw [← h.fibers s, Set.insert_eq_of_mem (show s ∈ {t | r t = r s} from rfl)]
    exact (F.admits_iff A r).mp h.1 _
  · intro ok
    have refl (x : S) : x ∈ F.neighbors A x := (ok x).restrict (by simp)
    have fits (x : S) : F.Cell A (F.neighbors A x) :=
      (ok x).restrict (Set.subset_insert _ _)
    have sub {x y : S} (h : y ∈ F.neighbors A x) : F.neighbors A x ⊆ F.neighbors A y :=
      fun z hz => (fits x).restrict (Set.pair_subset_iff.mpr ⟨h, hz⟩)
    refine ⟨_, F.neighbors A, (F.admits_iff A _).mpr ?_, ?_⟩
    · intro D
      by_cases reach : ∃ s, F.neighbors A s = D
      · obtain ⟨s, rfl⟩ := reach
        apply (fits s).restrict
        intro t same
        rw [← show F.neighbors A t = F.neighbors A s from same]
        exact refl t
      · exact ⟨fun s hs => (reach ⟨s, hs⟩).elim,
          Width.of_cover (fun _ x => (reach ⟨x.val, x.property⟩).elim)
            (fun _ => ⟨Classical.arbitrary A, funext fun x => (reach ⟨x.val, x.property⟩).elim⟩)⟩
    · intro U r yes x y eq
      exact Set.Subset.antisymm (sub (yes.subset _ eq.symm)) (sub (yes.subset _ eq))

end Rati.Physics.Embedded.ClosedSystem
