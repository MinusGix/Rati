/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMenu

/-!
# Executable synthesis and diagnosis on finite sets of cases

Only observed readings are tested. Give the commands in the order in which
to try them. Success can be replayed on the original physical circuit.
On failure one can shrink the rejected set to an inclusion-minimal witness.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {S O A I : Type} [DecidableEq O] (P : Plant S O A) (commands : List A)
  (goal : I → S → Bool)

def compatible (start : I → S) (U : Finset I) (o : O) :=
  U.filter fun i => P.sense (start i) = o

theorem compatible_eq (start : I → S) (U : Finset I) (o : O) :
    ↑(P.compatible start U o) = P.cell start ↑U o := by
  ext i
  simp [compatible, cell]

/-- Complete search without enumerating circuits or even the sensor alphabet. -/
def test : ℕ → (I → S) → Finset I → Bool
  | 0, start, U => decide (∀ i ∈ U, goal i (start i) = true)
  | k + 1, start, U => decide (∀ i ∈ U, (commands.any fun a =>
      test k (fun j => P.advance (start j) a)
        (P.compatible start U (P.sense (start i)))) = true)

variable (complete : ∀ a, a ∈ commands)

include complete in
theorem test_iff [Nonempty A] (n : ℕ) (start : I → S) (U : Finset I) :
    P.test commands goal n start U = true ↔
      P.Can (fun i s => goal i s = true) n start ↑U := by
  induction n generalizing start U with
  | zero => simp [test, Can]
  | succ n ih =>
    simp only [test, decide_eq_true_eq, List.any_eq_true, ih, compatible_eq, Can]
    constructor
    · intro h o
      by_cases seen : ∃ i ∈ U, P.sense (start i) = o
      · obtain ⟨i, hi, rfl⟩ := seen
        obtain ⟨a, _, ok⟩ := h i hi
        exact ⟨a, ok⟩
      · obtain ⟨a⟩ := ‹Nonempty A›
        exact ⟨a, (P.can_iff_plan ..).mpr ⟨Plan.fixed (fun _ => a),
          fun i hi => (seen ⟨i, hi.1, hi.2⟩).elim⟩⟩
    · intro h i _
      obtain ⟨a, ha⟩ := h (P.sense (start i))
      exact ⟨a, complete a, ha⟩

/-- Synthesize the first successful continuation. The fallback is irrelevant
on reachable histories of a passing test. -/
def synthesize (fallback : A) : (n : ℕ) → (I → S) → Finset I → Plan O A n
  | 0, _, _ => .done
  | k + 1, start, U =>
    let send (o : O) := (commands.find? fun a =>
      P.test commands goal k (fun i => P.advance (start i) a)
        (P.compatible start U o)).getD fallback
    .step send (fun o => synthesize fallback k (fun i => P.advance (start i) (send o))
      (P.compatible start U o))

private theorem first_passes (p : A → Bool) (fallback : A) (ok : commands.any p = true) :
    p ((commands.find? p).getD fallback) = true := by
  obtain ⟨a, ha, pass⟩ := List.any_eq_true.mp ok
  cases eq : commands.find? p with
  | none => exact (List.find?_eq_none.mp eq a ha pass).elim
  | some b => exact List.find?_some eq

/-- Finding a program only needs soundness of the listed commands. -/
theorem synthesize_ok (fallback : A) (n : ℕ) (start : I → S) (U : Finset I)
    (pass : P.test commands goal n start U = true) :
    ∀ i ∈ U, goal i ((P.synthesize commands goal fallback n start U).run P (start i)) = true := by
  induction n generalizing start U with
  | zero => exact of_decide_eq_true pass
  | succ n ih =>
    rw [test, decide_eq_true_eq] at pass
    intro i hi
    have next := first_passes commands _ fallback (pass i hi)
    rw [synthesize, Plan.run]
    exact ih _ _ next i (Finset.mem_filter.mpr ⟨hi, rfl⟩)

include complete in
/-- With a complete command menu, one explicit circuit suffices whenever
any circuit with any amount of memory would work. -/
theorem synthesis_iff (fallback : A) (n : ℕ) (start : I → S) (U : Finset I) :
    let C := (P.synthesize commands goal fallback n start U).compile fallback
    (∀ i ∈ U, goal i (atTime P C (start i) n).plant = true) ↔
      P.Can (fun i s => goal i s = true) n start ↑U := by
  let _ : Nonempty A := ⟨fallback⟩
  constructor
  · exact fun ok => (P.can_iff_circuit ..).mpr ⟨_, _, ok⟩
  · intro can i hi
    rw [Plan.compile_run]
    exact P.synthesize_ok commands goal fallback n start U
      ((P.test_iff commands goal complete ..).mpr can) i hi

section Shrink

variable [DecidableEq I] (n : ℕ) (start : I → S)

/-- Try each deletion in turn. Different orders may find different witnesses. -/
def shrink : List I → Finset I → Finset I
  | [], U => U
  | i :: rest, U =>
    shrink rest (if P.test commands goal n start (U.erase i) then U else U.erase i)

include complete in
private theorem shrink_spec [Nonempty A] (order : List I) (U : Finset I)
    (bad : P.test commands goal n start U = false) :
    let W := P.shrink commands goal n start order U
    W ⊆ U ∧ P.test commands goal n start W = false ∧
    ∀ i ∈ order, i ∈ W → P.test commands goal n start (W.erase i) = true := by
  have down (X Y : Finset I) (sub : X ⊆ Y)
      (h : P.test commands goal n start Y = true) : P.test commands goal n start X = true := by
    rw [test_iff P commands goal complete] at h ⊢
    exact h.restrict (Finset.coe_subset.mpr sub)
  induction order generalizing U with
  | nil => exact ⟨Finset.Subset.refl _, bad, by simp⟩
  | cons i order ih =>
    let X := if P.test commands goal n start (U.erase i) then U else U.erase i
    have sub : X ⊆ U := by
      unfold X
      split
      · exact Finset.Subset.refl _
      · exact Finset.erase_subset _ _
    have fail : P.test commands goal n start X = false := by
      unfold X
      split
      · exact bad
      · exact Bool.eq_false_iff.mpr ‹_›
    obtain ⟨smaller, reject, each⟩ := ih X fail
    let W := P.shrink commands goal n start order X
    refine ⟨smaller.trans sub, reject, fun j hj hjW => ?_⟩
    rcases List.mem_cons.mp hj with rfl | tail
    · by_cases pass : P.test commands goal n start (U.erase j) = true
      · exact down (W.erase j) (U.erase j)
          (Finset.subset_erase.mpr ⟨(Finset.erase_subset _ _).trans (smaller.trans sub),
            Finset.notMem_erase _ _⟩) pass
      · have miss : j ∉ X := by simp [X, pass]
        have absent : j ∉ W := fun mem => miss (smaller mem)
        exact (absent hjW).elim
    · exact each j tail hjW

include complete in
/-- For an impossible goal, a covering pass through the cases computes
a minimal impossible partial response of the actual menu. -/
theorem shrink_conflict [Nonempty A] (order : List I) (U : Finset I)
    (covers : ∀ i ∈ U, i ∈ order) (bad : P.test commands goal n start U = false) :
    let W := P.shrink commands goal n start order U
    W ⊆ U ∧ Conflict (P.menu n start (V := fun _ => Bool) goal) (fun _ => true) W := by
  obtain ⟨sub, fail, each⟩ := P.shrink_spec commands goal complete n start order U bad
  let W := P.shrink commands goal n start order U
  refine ⟨sub, ?_, fun T lt => ?_⟩
  · rw [fits_menu, ← test_iff P commands goal complete]
    exact Bool.eq_false_iff.mp fail
  · obtain ⟨i, hi, miss⟩ := Finset.exists_of_ssubset lt
    have ok := each i (covers i (sub hi)) hi
    rw [test_iff P commands goal complete] at ok
    rw [fits_menu]
    exact ok.restrict (Finset.coe_subset.mpr (Finset.subset_erase.mpr ⟨lt.1, miss⟩))

end Shrink
end Rati.Physics.Embedded.Plant
