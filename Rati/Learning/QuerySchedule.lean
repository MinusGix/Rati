/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Factorial.Basic

/-! # Queries that occupy almost all of arbitrarily late prefixes

Repeat each query on blocks that grow much faster than the total
length of all preceding blocks. One fixed schedule serves a countable
family of queries. Its construction requires no information about
the answers or their speed of convergence.
-/

@[expose] public section
noncomputable section

namespace Rati.Learning
open Set Filter
open scoped Topology

variable {ι : Type*} {S : ℕ → ι} {i : ι} {m n : ℕ} {ε : ℝ}

def DominantBlocks (S : ℕ → ι) : Prop :=
  ∀ i, ∀ ε > (0 : ℝ), ∀ N : ℕ,
    ∃ a b : ℕ, N ≤ a ∧ a < b ∧ (a : ℝ) < ε * b ∧ ∀ j ∈ Ico a b, S j = i

namespace DominantBlocks

def start (n : ℕ) := Nat.factorial (n + 1)

theorem start_strict : StrictMono start := by
  intro m n h
  exact (Nat.factorial_lt (Nat.succ_pos m)).mpr (Nat.succ_lt_succ h)

theorem start_ratio (hε : 0 < ε) :
    ∀ᶠ n in atTop, (start n : ℝ) < ε * start (n + 1) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hn' : (k : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 1 < ε * ((n : ℝ) + 1 + 1) := (div_lt_iff₀' hε).mp
    (hk.trans_le (by linarith only [hn']))
  have hp : (0 : ℝ) < start n := by exact_mod_cast Nat.factorial_pos (n + 1)
  have he : start (n + 1) = (n + 1 + 1) * start n := Nat.factorial_succ (n + 1)
  rw [he, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  exact lt_mul_of_one_lt_left hp ht

theorem block_exists (j : ℕ) : ∃ n, j < start (n + 1) :=
  ⟨j, lt_of_lt_of_le (by omega : j < j + 1 + 1) (Nat.self_le_factorial _)⟩

/-- Find the first block whose upper endpoint is past this time. -/
def blockIndex (j : ℕ) := Nat.find (block_exists j)

theorem blockIndex_eq (hj : m ∈ Ico (start n) (start (n + 1))) : blockIndex m = n := by
  apply le_antisymm (Nat.find_min' (block_exists m) hj.2)
  have ht : m < start (blockIndex m + 1) := Nat.find_spec (block_exists m)
  exact Nat.le_of_lt_succ (start_strict.lt_iff_lt.mp (hj.1.trans_lt ht))

/-- The first component of a natural-number pairing repeats every
index arbitrarily far out in the list of blocks. -/
def schedule (z : ℕ → ι) (j : ℕ) := z (Nat.unpair (blockIndex j)).1

theorem of_surjective {z : ℕ → ι} (hz : Function.Surjective z) :
    DominantBlocks (schedule z) := by
  intro i ε hε N
  obtain ⟨k, rfl⟩ := hz i
  obtain ⟨B, hB⟩ := eventually_atTop.1 (start_ratio hε)
  let n := Nat.pair k (max N B)
  have hn : max N B ≤ n := Nat.right_le_pair _ _
  have hl : N ≤ start n :=
    ((le_max_left _ _).trans hn).trans ((Nat.le_succ n).trans (Nat.self_le_factorial _))
  refine ⟨_, _, hl, start_strict (Nat.lt_succ_self n),
    hB n ((le_max_right _ _).trans hn), fun j hj => ?_⟩
  rw [schedule, blockIndex_eq hj, show n = Nat.pair k (max N B) from rfl, Nat.unpair_pair]

theorem exists_schedule (ι : Type*) [Countable ι] [Nonempty ι] :
    ∃ S : ℕ → ι, DominantBlocks S := by
  obtain ⟨z, hz⟩ := (countable_univ (α := ι)).exists_eq_range univ_nonempty
  exact ⟨_, of_surjective (range_eq_univ.mp hz.symm)⟩

end DominantBlocks
end Rati.Learning
