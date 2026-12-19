/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPeriod
public import Rati.Physics.ControlWordSearch
import Mathlib.Data.Fintype.Pi

/-!
# Measuring a period using finite representatives

An edge from a representative word to the next representative gives
a difference of lengths. All of these differences are multiples of the
period. Conversely every closed walk gives a sum of such differences.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} [DecidableEq X] (E : EditAction X A)
  (alphabet : List A) (S : Finset X) (pool : List (List A))

def wordRow (w : List A) (x : S) := E.execute w x.val

/-- One initial test and one test for each transition out of a representative. -/
def nextWords := [] :: pool.flatMap fun w => alphabet.map fun a => w ++ [a]

def differences :=
  (nextWords alphabet pool).flatMap fun u => pool.map fun v =>
    if E.wordRow S u = E.wordRow S v then
      if u.length ≤ v.length then v.length - u.length else u.length - v.length
    else 0

/-- The gcd of discrepancies in the lengths of equivalent experiments. -/
def measure := (E.differences alphabet S pool).foldr Nat.gcd 0

private theorem gcd_list (k : ℕ) (l : List ℕ) :
    k ∣ l.foldr Nat.gcd 0 ↔ ∀ a ∈ l, k ∣ a := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [Nat.dvd_gcd_iff, ih]

theorem dvd_measure_iff (k : ℕ) :
    k ∣ E.measure alphabet S pool ↔
      ∀ u ∈ nextWords alphabet pool, ∀ v ∈ pool, E.wordRow S u = E.wordRow S v →
        u.length ≡ v.length [MOD k] := by
  rw [measure, gcd_list]
  simp only [differences, List.mem_flatMap, List.mem_map]
  constructor
  · intro ok u hu v hv eq
    have test := ok _ ⟨u, hu, v, hv, rfl⟩
    rw [ite_eq_left eq] at test
    by_cases le : u.length ≤ v.length
    · rw [ite_eq_left le] at test
      exact (Nat.modEq_iff_dvd' le).mpr test
    · rw [ite_eq_right le] at test
      exact ((Nat.modEq_iff_dvd' (le_of_not_ge le)).mpr test).symm
  · rintro ok _ ⟨u, hu, v, hv, rfl⟩
    split
    · rename_i eq
      have same := ok u hu v hv eq
      split
      · exact (Nat.modEq_iff_dvd' ‹_›).mp same
      · exact (Nat.modEq_iff_dvd' (le_of_not_ge ‹_›)).mp same.symm
    · exact dvd_zero _

omit [DecidableEq X] in
theorem wordRow_append {u v : List A} (eq : E.wordRow S u = E.wordRow S v) (w : List A) :
    E.wordRow S (u ++ w) = E.wordRow S (v ++ w) := by
  funext z
  rw [wordRow, wordRow, execute_append, execute_append]
  exact congrArg _ (congrFun eq z)

variable (all : ∀ a, a ∈ alphabet)
  (cover : ∀ w, ∃ u ∈ pool, E.wordRow S u = E.wordRow S w)
include all cover

private theorem reaches (w : List A) :
    ∃ u ∈ pool, E.wordRow S u = E.wordRow S w ∧
      u.length ≡ w.length [MOD E.measure alphabet S pool] := by
  have step := (E.dvd_measure_iff alphabet S pool _).mp (dvd_refl _)
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨u, hu, eq⟩ := cover []
    exact ⟨u, hu, eq, (step [] List.mem_cons_self u hu eq.symm).symm⟩
  | append_singleton w a ih =>
    obtain ⟨u, hu, eq, phase⟩ := ih
    obtain ⟨v, hv, hit⟩ := cover (u ++ [a])
    have mem : u ++ [a] ∈ nextWords alphabet pool :=
      List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨a, all a, rfl⟩⟩)
    refine ⟨v, hv, hit.trans (E.wordRow_append S eq [a]), ?_⟩
    apply (step _ mem v hv hit.symm).symm.trans
    simp only [List.length_append, List.length_singleton]
    exact phase.add_right 1

/-- The representatives need only be complete. They may have been
computed on a larger domain, which permits reuse after deleting blocks. -/
theorem measure_eq [Nonempty A] (h : E.Restorable ↑S) :
    E.measure alphabet S pool = E.period ↑S := by
  apply Nat.dvd_antisymm
  · apply (h.dvd_period_iff _).mpr
    rintro _ ⟨w, rfl, neutral⟩
    obtain ⟨u, hu, eq, phase⟩ := E.reaches alphabet S pool all cover w
    have idw : E.wordRow S w = E.wordRow S [] := funext fun z => neutral z.val z.property
    have zero := (E.dvd_measure_iff alphabet S pool _).mp (dvd_refl _) []
      List.mem_cons_self u hu (eq.trans idw).symm
    exact Nat.modEq_zero_iff_dvd.mp (zero.trans phase).symm
  · exact (E.dvd_measure_iff alphabet S pool _).mpr fun _ _ _ _ eq =>
      h.congruent fun z hz => congrFun eq ⟨z, hz⟩

end Rati.Physics.EditAction
