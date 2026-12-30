/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceTotal
import Rati.LogicalInduction.CompactExistenceUniform

/-!
# A single quote that cannot be chosen uniformly

An input admits many full witness paths. We ask for just one
coordinate of some such path, allowing the completion to depend
arbitrarily on the input. In the binary encoding the first bit
already says whether the first decoded symbol is zero.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

def QuoteRule (T : Family I) (D : Prices) (z : ℕ × ℕ) :=
  ∃ f : Bits → ℚ, Observable f ∧ ∀ u ∈ region T D,
    ∃ P, Admits D P ∧ Protects bits bitPayoff (T u) P ∧ P z.1 z.2 = f u

theorem Solver.quoteRule (h : Solver T D) (z : ℕ × ℕ) : QuoteRule T D z := by
  obtain ⟨f, seen, ok⟩ := h
  exact ⟨_, seen z.1 z.2, fun u hit => ⟨_, (ok u hit).1, (ok u hit).2, rfl⟩⟩

def HardAt (T : Family I) (D : Prices) (z : ℕ × ℕ) :=
  region T D = Set.univ ∧ ¬ QuoteRule T D z

def Hard (T : Family I) (D : Prices) := ∃ z, HardAt T D z

theorem Hard.no_solver (h : Hard T D) : ¬ Solver T D := by
  obtain ⟨z, _, miss⟩ := h
  exact fun solve => miss (solve.quoteRule z)

theorem first_mark (ok : Branch.Decodes u a) : u 0 = true ↔ a 0 = 0 := by
  obtain ⟨n, matchAt⟩ := ok 0
  constructor
  · intro yes
    have step : Branch.decode u 0 1 = some 0 := by
      change (if 0 = 0 ∧ u 0 then some 0 else none) = some 0
      simp [yes]
    exact Branch.unique matchAt step
  intro zero
  rw [zero] at matchAt
  clear ok
  induction n with
  | zero => simp [Branch.decode] at matchAt
  | succ n ih =>
    rw [Branch.decode] at matchAt
    split at matchAt
    next q eq =>
      have hit := Option.some.inj matchAt
      exact ih (eq.trans (congrArg some hit))
    next eq =>
      split at matchAt
      next h =>
        have second := Option.some.inj matchAt
        have step : n = 0 := by
          rw [← Nat.pair_unpair n, h.1, second]
          rfl
        exact step ▸ h.2
      contradiction

theorem obstructed {z : ℕ × ℕ} (existsAll : region T D = Set.univ)
    (blocked : Comparison.Obstruction L) (test : ℚ → Prop)
    (law : ∀ u P, Protects bits bitPayoff (T u) P →
      ∃ a, (∀ n, L u (node a n)) ∧ (test (P z.1 z.2) ↔ a 0 = 0)) : HardAt T D z := by
  refine ⟨existsAll, ?_⟩
  rintro ⟨f, obs, yes⟩
  have split : Borel {u | test (f u)} :=
    obs.test (A := fun p => {_u | test p}) fun _ => Borel.const _
  apply blocked _ split
  intro u
  obtain ⟨P, _, safe, eq⟩ := yes u (existsAll.symm ▸ Set.mem_univ u)
  obtain ⟨a, good, matchAt⟩ := law u P safe
  exact ⟨a, good, by rw [eq] at matchAt; exact matchAt⟩

theorem binary_choice (total : ∀ u, Through (L u)) (blocked : Comparison.Obstruction L) :
    HardAt (bet (watch L)) binary (0,0) := by
  have yes : region (bet (watch L)) binary = Set.univ := by
    rw [binary_law]
    exact Set.eq_univ_of_forall total
  refine obstructed (z := (0,0)) yes blocked (fun p => Profile.bit p = true) ?_
  intro u P safe
  obtain ⟨a, seen, good⟩ := watch_iff.mp safe
  exact ⟨a, good, first_mark seen⟩

theorem rational_choice (total : ∀ u, Through (L u)) (blocked : Comparison.Obstruction L) :
    HardAt (bet (challenge L)) rational (0,0) := by
  have yes : region (bet (challenge L)) rational = Set.univ := by
    rw [rational_law]
    exact Set.eq_univ_of_forall total
  exact obstructed (z := (0,0)) yes blocked (fun p => p.den - 1 = 0)
    fun _ P safe => ⟨digits P, challenge_correct.mp safe, Iff.rfl⟩

end Existence

end Rati.LogicalInduction.Compact
