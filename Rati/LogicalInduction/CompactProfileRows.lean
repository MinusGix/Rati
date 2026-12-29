/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileRealization
import Rati.LogicalInduction.CompactProfileReduction

/-!
# One explicit countable family that no finite family can replace

On day n + 1 at most one trader is active. Its index is the row of
cell n under the standard pairing of natural numbers. It activates
if the preceding diagonal quote was exactly one.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier
variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}

def tick (i : ℕ) (u : Bits) (n : ℕ) :=
  decide (0 < n) && decide ((n-1).unpair.1 = i) && u (n-1)

theorem tick_past (i : ℕ) : Past (tick i) := by
  intro u v n same
  cases n with
  | zero => simp [tick]
  | succ n => simp only [tick, Nat.add_sub_cancel, same n (Nat.lt_succ_self n)]

theorem tick_pair (u : Bits) (i j : ℕ) : tick i u (Nat.pair i j + 1) = u (Nat.pair i j) := by
  simp [tick]

theorem unique {j : ℕ} (a : tick i u n = true) (b : tick j u n = true) : i = j := by
  simp only [tick, Bool.and_eq_true, decide_eq_true_eq] at a b
  exact a.1.2.symm.trans b.1.2

theorem tick_iff (i : ℕ) (u : Bits) :
    Quiet (tick i u) ↔ Quiet (fun j => u (Nat.pair i j)) := by
  constructor
  · rintro ⟨N, off⟩
    refine ⟨N, fun j le => ?_⟩
    exact (tick_pair u i j).symm.trans (off _
      ((le.trans (Nat.right_le_pair ..)).trans (Nat.le_succ _)))
  rintro ⟨N, off⟩
  let K := (range N).sup (Nat.pair i)
  refine ⟨K+2, fun n le => ?_⟩
  by_cases eq : (n-1).unpair.1 = i
  · let j := (n-1).unpair.2
    have pair : Nat.pair i j = n-1 := eq ▸ Nat.pair_unpair (n-1)
    have high : N ≤ j := by
      by_contra! early
      have small : Nat.pair i j ≤ K := le_sup (mem_range.mpr early)
      omega
    have zero : u (n-1) = false := pair ▸ off j high
    simp [tick, zero]
  simp [tick, eq]

def rows (i : ℕ) : Strategy := run (tick i)

theorem joint_rows : Joint rows Rows := by
  intro P
  rw [protects_iff]
  exact forall_congr' fun i => (run_safe (tick i) P).trans (tick_iff _ _)

theorem rows_read : LocalOrders rows := fun i => (tick_past i).locality

theorem rows_floor : ∀ i, Funded (rows i) := fun i => run_funded (tick i)

theorem rows_causal : ∀ i, IsCausal (rows i) := fun i => (tick_past i).causal

theorem rows_class : PiThree Rows := joint_rows.piThree rows_read

/-- Agreement even just on the binary chart is impossible. -/
theorem no_finite {I : Type*} [Finite I] (U : I → Strategy) (read : LocalOrders U) :
    ∃ u, ¬ (Protects bits bitPayoff U (quote u) ↔
      Protects bits bitPayoff rows (quote u)) := by
  by_contra! same
  have eq : Rows = {u | Safe (sheet U) u} := by
    ext u
    have law := (same u).trans (joint_rows (quote u))
    rw [tape_quote, protects_iff] at law
    exact law.symm
  exact rows_strict (eq.symm ▸ (finite (sheet_reads read) : PiThree {u | Safe (sheet U) u}ᶜ))

end Rati.LogicalInduction.Compact.Profile
