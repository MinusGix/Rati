/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlLatency
public import Rati.Physics.ControlSearch
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# From a fixed deadline to arbitrary finite time

All suffixes of a plan can be replaced in parallel when an earlier layer of
achievable transformations contains a later one. A shortest implementation
therefore has no such repetition. With waiting, each tick up to the minimum
duration must introduce a previously unavailable transformation.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A I : Type} {P : Plant S O A}

theorem shift {i j : ℕ} (sub : ∀ f, P.Implements j f → P.Implements i f)
    (k : ℕ) : ∀ f, P.Implements (j + k) f → P.Implements (i + k) f := by
  induction k with
  | zero => exact sub
  | succ k ih =>
    rintro _ ⟨p, rfl⟩
    cases p with
    | step send next =>
      have tail (o) := ih _ (show P.Implements (j + k) ((next o).run P) from ⟨_, rfl⟩)
      unfold Implements at tail
      choose q eq using tail
      exact ⟨.step send q, funext fun s => by rw [Plan.run, Plan.run, eq]⟩

/-- Every later layer contains something the earlier one lacked. No bound
on the number of sensor histories is needed. -/
theorem Effect.fresh (x : P.Effect) {i j : ℕ} (h : i < j) (le : j ≤ x.duration) :
    ∃ f, P.Implements j f ∧ ¬ P.Implements i f := by
  by_contra! old
  have ok := x.fastest
  rw [← Nat.add_sub_of_le le] at ok
  have low := x.least (shift old _ _ ok)
  omega

variable [Fintype S]

/-- A bound for a general finite plant, including plants with no way to wait. -/
theorem Effect.duration_bound (x : P.Effect) :
    x.duration < 2 ^ (Fintype.card S ^ Fintype.card S) := by
  classical
  let layer (i : Fin (x.duration + 1)) : Set (S → S) := {f | P.Implements i.val f}
  have ne (i j : Fin (x.duration + 1)) (lt : i < j) : layer i ≠ layer j := by
    obtain ⟨f, later, earlier⟩ := x.fresh (i := i.val) (j := j.val) lt (Nat.le_of_lt_succ j.isLt)
    exact fun eq => earlier (show f ∈ layer i from eq.symm ▸ (show f ∈ layer j from later))
  have inj : Function.Injective layer := fun i j eq =>
    le_antisymm (le_of_not_gt fun h => ne j i h eq.symm) (le_of_not_gt fun h => ne i j h eq)
  have size := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_fin, Fintype.card_set, Fintype.card_fun] at size

/-- With waiting, only one spot in the bound per possible transformation. -/
theorem Effect.duration_bound_wait (x : P.Effect) (wait : P.Implements 1 id) :
    x.duration < Fintype.card S ^ Fintype.card S := by
  classical
  have every (j : Fin (x.duration + 1)) : ∃ y : P.Effect, y.duration = j.val := by
    cases j with
    | mk j le =>
      cases j with
      | zero => exact ⟨1, (duration_zero _).mpr rfl⟩
      | succ j =>
        obtain ⟨f, later, earlier⟩ := x.fresh (Nat.lt_succ_self j) (Nat.le_of_lt_succ le)
        let y : P.Effect := ⟨f, j + 1, later⟩
        have low : ¬ y.duration ≤ j := mt (y.by_deadline wait j).mpr earlier
        have high := y.least later
        exact ⟨y, show y.duration = j + 1 by omega⟩
  choose y cost using every
  have inj : Function.Injective (fun j => (y j).act) := by
    intro i j eq
    have e : y i = y j := Effect.ext (fun s => congrFun eq s)
    exact Fin.ext ((cost i).symm.trans (by rw [e, cost]))
  have size := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_fin, Fintype.card_fun] at size

variable (P) (goal : I → S → Prop) (start : I → S) (D : Set I)

omit [Fintype S] in
theorem ever_iff_effect : (∃ n, P.Can goal n start D) ↔
    ∃ x : P.Effect, ∀ i ∈ D, goal i (x.act (start i)) := by
  simp only [can_iff_plan]
  constructor
  · rintro ⟨_, p, ok⟩
    exact ⟨Effect.ofPlan P p, ok⟩
  · rintro ⟨x, ok⟩
    obtain ⟨p, eq⟩ := x.fastest
    exact ⟨_, p, fun i hi => by rw [eq]; exact ok i hi⟩

/-- A complete search horizon for goals involving any number of contexts. -/
theorem ever_iff_bounded : (∃ n, P.Can goal n start D) ↔
    ∃ n < 2 ^ (Fintype.card S ^ Fintype.card S), P.Can goal n start D := by
  refine ⟨fun yes => ?_, fun ⟨n, _, ok⟩ => ⟨n, ok⟩⟩
  obtain ⟨x, ok⟩ := (P.ever_iff_effect ..).mp yes
  obtain ⟨p, eq⟩ := x.fastest
  exact ⟨x.duration, x.duration_bound,
    (P.can_iff_plan ..).mpr ⟨p, fun i hi => by rw [eq]; exact ok i hi⟩⟩

theorem ever_iff_wait (wait : P.Implements 1 id) : (∃ n, P.Can goal n start D) ↔
    P.Can goal (Fintype.card S ^ Fintype.card S - 1) start D := by
  refine ⟨fun yes => ?_, fun ok => ⟨_, ok⟩⟩
  obtain ⟨x, ok⟩ := (P.ever_iff_effect ..).mp yes
  have le := x.duration_bound_wait wait
  obtain ⟨p, eq⟩ := (x.by_deadline wait (Fintype.card S ^ Fintype.card S - 1)).mpr (by omega)
  exact (P.can_iff_plan ..).mpr ⟨p, fun i hi => by rw [eq]; exact ok i hi⟩

/-- Test shorter times first without allocating a list of all deadlines. -/
def scan (ok : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | start, n + 1 => if ok start then some start else scan ok (start + 1) n

private theorem scan_eq (ok : ℕ → Bool) (s n : ℕ) :
    scan ok s n = (List.range' s n).find? ok := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [scan, List.range'_succ, List.find?_cons, ih]
    cases ok s <;> rfl

section Search

variable [DecidableEq O] (commands : List A) (target : I → S → Bool)

/-- The bound is exclusive. Use synthesis at the returned deadline. -/
def deadline? (cases : Finset I) (bound : ℕ) : Option ℕ :=
  scan (fun n => P.test commands target n start cases) 0 bound

variable [Nonempty A] (complete : ∀ a, a ∈ commands)
include complete

omit [Fintype S] in
theorem deadline_some (cases : Finset I) (bound n : ℕ) :
    P.deadline? start commands target cases bound = some n ↔
      P.Can (fun i s => target i s = true) n start ↑cases ∧ n < bound ∧
      ∀ k < n, ¬ P.Can (fun i s => target i s = true) k start ↑cases := by
  simp [deadline?, scan_eq, List.find?_range'_eq_some, List.mem_range'_1,
    ← Bool.not_eq_true, P.test_iff commands target complete]

omit [Fintype S] in
theorem deadline_none (cases : Finset I) (bound : ℕ) :
    P.deadline? start commands target cases bound = none ↔
      ∀ k < bound, ¬ P.Can (fun i s => target i s = true) k start ↑cases := by
  simp [deadline?, scan_eq, P.test_iff commands target complete]

/-- The specified finite search is complete even without an idle command. -/
theorem deadline_none_ever (cases : Finset I) :
    P.deadline? start commands target cases (2 ^ (Fintype.card S ^ Fintype.card S)) = none ↔
      ¬ ∃ k, P.Can (fun i s => target i s = true) k start ↑cases := by
  rw [P.deadline_none start commands target complete, P.ever_iff_bounded]
  simp

theorem deadline_none_wait (cases : Finset I) (wait : P.Implements 1 id) :
    P.deadline? start commands target cases (Fintype.card S ^ Fintype.card S) = none ↔
      ¬ ∃ k, P.Can (fun i s => target i s = true) k start ↑cases := by
  rw [P.deadline_none start commands target complete]
  refine ⟨fun miss hit => ?_, fun no k _ ok => no ⟨k, ok⟩⟩
  have pos : 0 < Fintype.card S ^ Fintype.card S := by
    by_cases h : Fintype.card S = 0
    · simp [h]
    · exact Nat.pow_pos (Nat.pos_of_ne_zero h)
  exact miss _ (Nat.sub_lt pos Nat.one_pos) ((P.ever_iff_wait _ _ _ wait).mp hit)

end Search

end Rati.Physics.Embedded.Plant
