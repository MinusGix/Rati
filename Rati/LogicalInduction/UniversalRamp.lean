/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalExtension

/-!
# Choosing a growing sequence of eventually admissible scales

Approximate the upper cut from inside the set of feasible scales.
Admit each candidate only on dates when its permanent feasibility is
guaranteed. Taking a finite maximum preserves an actual candidate, so
the individual constraints need no monotonicity or closure property.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- A fixed scale may start to work at any date, then must work forever. -/
def EventualScales (allow : ℕ → R → Prop) : Set R :=
  {c | 0 ≤ c ∧ ∃ m, ∀ i ≥ m, allow i c}

/-- Approach the upper cut monotonically while meeting the daily
constraint from some date onward. The field need not contain the cut. -/
theorem ramp [Archimedean R] {allow : ℕ → R → Prop}
    (zero : (0 : R) ∈ EventualScales allow) (cap : BddAbove (EventualScales allow)) :
    ∃ a : ℕ → R, Monotone a ∧ (∀ i, a i ∈ EventualScales allow) ∧
      (∃ m, ∀ i ≥ m, allow i (a i)) ∧
      ∀ ε : R, 0 < ε → ∃ m, ∀ i ≥ m, ∀ c ∈ EventualScales allow, c ≤ a i + ε := by
  choose b feasible close using fun k : ℕ =>
    near_max ⟨0, zero⟩ cap (show 0 < (1 / 2 : R) ^ (k + 1) by positivity)
  choose start ready using fun k => (feasible k).2
  let active (i : ℕ) := insert (0 : R) (((range (i + 1)).filter fun k => start k ≤ i).image b)
  let a (i : ℕ) := (active i).max' (insert_nonempty _ _)
  have mem (i : ℕ) (c : R) : c ∈ active i ↔
      c = 0 ∨ ∃ k, (k ≤ i ∧ start k ≤ i) ∧ b k = c := by
    simp only [active, mem_insert, mem_image, mem_filter, mem_range, Nat.lt_succ_iff]
  have chosen (i : ℕ) := (mem i (a i)).mp ((active i).max'_mem _)
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro i j le
    apply (active j).le_max'
    apply (mem j _).mpr
    rcases chosen i with h | ⟨k, ⟨early, live⟩, eq⟩
    · exact Or.inl h
    exact Or.inr ⟨k, ⟨early.trans le, live.trans le⟩, eq⟩
  · intro i
    rcases chosen i with h | ⟨k, _, eq⟩
    · exact h.symm ▸ zero
    exact eq ▸ feasible k
  · obtain ⟨m, ok⟩ := zero.2
    refine ⟨m, fun i hi => ?_⟩
    rcases chosen i with h | ⟨k, ⟨_, live⟩, eq⟩
    · exact h.symm ▸ ok i hi
    exact eq ▸ ready k i live
  intro ε pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1 / 2 : R) < 1)
  refine ⟨max k (start k), fun i hi c hc => ?_⟩
  have le : b k ≤ a i := (active i).le_max' _ ((mem i _).mpr (Or.inr ⟨k, max_le_iff.mp hi, rfl⟩))
  exact (close k c hc).trans (add_le_add le ((pow_le_pow_of_le_one
    (by norm_num) (by norm_num) (Nat.le_succ k)).trans hk.le))

end Rati.LogicalInduction.Universal
