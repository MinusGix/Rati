/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSingleSearch
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Deciding arbitrary start-dependent goals by clock phases

On a restorable domain compute one set of successful residues for
each observation class. Test the finite intersection of the resulting
periodic sets. The common phase is not necessarily a feasible deadline.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X O A : Type} [Fintype X] [DecidableEq X]
  (E : EditAction X A) (alphabet : List A) (all : ∀ a, a ∈ alphabet)
  (goal : X → X → Bool)

abbrev Schedule := ℕ × Finset ℕ

/-- The period and the set of successful phases on one class. -/
def schedule (S : Finset X) : Schedule :=
  let pool := E.projectWords alphabet S
  let d := E.measure alphabet S pool
  let good := pool.filter fun w => decide (∀ z : S, goal z.val (E.execute w z.val))
  (d, (good.map fun w => w.length % d).toFinset)

include all in
theorem mem_schedule [Nonempty A] (S : Finset X) (h : E.Restorable ↑S) (k : ℕ) :
    let s := E.schedule alphabet goal S
    k % s.1 ∈ s.2 ↔
      ∃ w : List A, w.length ≡ k [MOD E.period ↑S] ∧ ∀ z ∈ S, goal z (E.execute w z) := by
  simp only [schedule, E.project_period alphabet all S S (Finset.Subset.refl _) h,
    List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨w, ⟨_, ok⟩, len⟩
    exact ⟨w, len, fun z hz => ok ⟨z, hz⟩⟩
  · rintro ⟨w, phase, ok⟩
    obtain ⟨u, hu, eq⟩ := E.project_complete alphabet all S w
    have same (z : S) : E.execute u z.val = E.execute w z.val := congrFun eq z
    refine ⟨u, ⟨hu, fun z => by rw [same]; exact ok _ z.property⟩, ?_⟩
    exact (h.congruent (u := u) (v := w) (fun z hz => same ⟨z, hz⟩)).trans phase

variable [DecidableEq O] (sense : X → O) (D : Finset X)

/-- Repeated classes and identical schedules need only be tested once. -/
def schedules : Finset Schedule :=
  let sep := E.distinguish alphabet sense
  let classes := Finset.univ.image (classStarts D sep)
  classes.image (E.schedule alphabet goal)

def acceptsPhase (s : Finset Schedule) (k : ℕ) :=
  decide (∀ a : s, k % a.val.1 ∈ a.val.2)

def checkTask :=
  let s := E.schedules alphabet goal sense D
  decide (∃ k : Fin (s.lcm Prod.fst), acceptsPhase s k)

variable [Nonempty A] (h : E.Restorable ↑D)
include all h

theorem acceptsPhase_iff (k : ℕ) :
    acceptsPhase (E.schedules alphabet goal sense D) k = true ↔
      E.TimedWords sense ↑D (fun x y => goal x y) k := by
  let s := E.distinguish alphabet sense
  have each (x : D) : E.Restorable ↑(classStarts D s x) := by
    rw [show (classStarts D s x : Set X) = _ from E.classStarts_eq alphabet all sense D x]
    exact h.cell sense x.val
  simp only [acceptsPhase, decide_eq_true_eq, Subtype.forall, schedules,
    Finset.forall_mem_image, Finset.mem_univ, forall_const]
  have eq (x : D) := E.mem_schedule alphabet all goal (classStarts D s x) (each x) k
  simp only [← Finset.mem_coe, s, E.classStarts_eq alphabet all sense D] at eq
  exact ⟨fun ok x hx => (eq ⟨x, hx⟩).mp (ok x hx),
    fun ok x hx => (eq ⟨x, hx⟩).mpr (ok x hx)⟩

theorem positive_schedules :
    (E.schedules alphabet goal sense D).lcm Prod.fst ≠ 0 := by
  rw [Finset.lcm_ne_zero_iff]
  simp only [schedules, Finset.forall_mem_image, Finset.mem_univ, forall_const]
  intro x
  let S := classStarts D (E.distinguish alphabet sense) x
  have ready : E.Restorable ↑S := by
    rw [show (S : Set X) = _ from E.classStarts_eq alphabet all sense D x]
    exact h.cell sense x.val
  exact (E.project_period alphabet all S S (Finset.Subset.refl _) ready).trans_ne
    ready.period_spec.1.ne'

/-- For arbitrary start-dependent goals, the possible phases in one
common cycle suffice. We do not search through possible controller states. -/
theorem checkTask_iff :
    E.checkTask alphabet goal sense D = true ↔ ∃ n,
      (E.feedback sense).Can (fun x y => goal x y) n id ↑D := by
  let s := E.schedules alphabet goal sense D
  let m := s.lcm Prod.fst
  rw [checkTask, decide_eq_true_eq, h.timed_iff]
  constructor
  · rintro ⟨k, works⟩
    exact ⟨k.val, (E.acceptsPhase_iff alphabet all goal sense D h _).mp works⟩
  · rintro ⟨n, works⟩
    have test := (E.acceptsPhase_iff alphabet all goal sense D h n).mpr works
    have pos : 0 < m := Nat.pos_of_ne_zero (E.positive_schedules alphabet all goal sense D h)
    refine ⟨⟨n % m, Nat.mod_lt n pos⟩, ?_⟩
    rw [acceptsPhase, decide_eq_true_eq] at test ⊢
    intro a
    change n % m % a.val.1 ∈ a.val.2
    rw [Nat.mod_mod_of_dvd _ (show a.val.1 ∣ m from Finset.dvd_lcm a.property)]
    exact test a

theorem checkTask_circuit_iff :
    E.checkTask alphabet goal sense D = true ↔
      ∃ n, ∃ (M : Type) (C : Embedded.Circuit M O A), ∀ x ∈ D,
        goal x (Embedded.atTime (E.feedback sense) C x n).plant := by
  simp only [E.checkTask_iff alphabet all goal sense D h, Embedded.Plant.can_iff_circuit,
    id_eq, Finset.mem_coe]

end Rati.Physics.EditAction
