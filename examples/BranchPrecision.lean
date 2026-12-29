/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchPrecision
import Rati.LogicalInduction.BranchResolution
import Rati.LogicalInduction.BranchSparse
import Rati.LogicalInduction.BranchMeter

/-!
# Exact display thresholds over the rationals

Errors here are measured in units of the current radius. The deadlines
refer to one order. The profit example includes every order still open.
-/

namespace BranchPrecisionExamples

open Rati.LogicalInduction Universal Universal.Interval Branching Branching.Display

theorem deadlines {δ : ℚ} (nn : 0 ≤ δ) :
    (Locks 1 δ ↔ δ < 1 / 4) ∧ (Locks 2 δ ↔ δ < 9 / 16) ∧ (Locks 3 δ ↔ δ < 41 / 64) := by
  rw [locks_iff nn, locks_iff nn, locks_iff nn]
  norm_num [margin]

/-- At the two-day boundary, waiting one additional day earns a
margin of 5/64. After 21 blocks even the open position is covered. -/
theorem extra_day :
    ¬ Locks 2 (9 / 16 : ℚ) ∧ Locks 3 (9 / 16 : ℚ) ∧
      ∀ (S : ℕ → ℚ) (P : Market Unit ℚ), Compatible (9 / 16) S P →
        ∀ w ∈ (stream ℚ (blocks 3 S)).atDay 63,
          5 / 64 ≤ worldProfit P payoff (orders 3 S) w 63 := by
  obtain ⟨_, two, three⟩ := deadlines (δ := 9 / 16) (by norm_num)
  refine ⟨mt two.mp (lt_irrefl _), three.mpr (by norm_num), ?_⟩
  intro S P ok w live
  have h := profit ok (by decide : 0 < 3) live
  norm_num [margin] at h
  exact h

/-- At exactly two thirds no finite deadline suffices. Even a causal
trader permitted to wait and rebalance indefinitely cannot force a win. -/
theorem critical :
    (∀ L, ¬ Locks L (2 / 3 : ℚ)) ∧ ¬ Forces (2 / 3 : ℚ) := by
  refine ⟨fun L => ?_, by simp [forces_iff]⟩
  rw [locks_iff (by norm_num : (0 : ℚ) ≤ 2 / 3), margin, not_lt]
  exact sub_le_self _ (by positivity)

/-- Freezing any one day's error forever would permit exploitation.
Despite unbounded total gap, the varying schedule hides a safe market. -/
theorem changing_precision :
    (∀ i, Forces (Sparse.δ i)) ∧
    (∀ k, mass Set.univ (gap Sparse.δ) (Sparse.start k) = (k : ℚ) / 3) ∧
    Conceals Sparse.δ ∧ ¬ ForcesAt Sparse.δ := by
  have hide := Sparse.finite.conceals (fun i => (Sparse.bounds i).1)
  exact ⟨fun i => forces_iff.mpr (Sparse.bounds i), Sparse.raw, hide,
    fun force => hide.possible force.rulesOut⟩

open Branching.Display.Reading

/-- Day one after a false bit has center 1/4. Compare the two limiting
prices obtained by continuing constantly to the left or right. -/
def reports (bits : ℕ) : ℚ × ℚ :=
  (nearest (fun _ => bits) 1 (1 / 6), nearest (fun _ => bits) 1 (1 / 3))

#guard [1, 2, 3].map reports = [(0, 1 / 2), (1 / 4, 1 / 4), (1 / 8, 3 / 8)]

def fewer (i : ℕ) := if Nat.sqrt i * Nat.sqrt i = i then 2 * i - 1 else 2 * i

/-- At the precision where nearest rounding fails, truncation succeeds.
Under nearest rounding, dropping a bit even just on square dates suffices. -/
theorem rounding :
    Wins (nearest (R := ℚ) fewer) ∧
    ¬ Wins (nearest (R := ℚ) (fun i => 2 * i)) ∧
    Wins (nearest (R := ℚ) (fun i => 2 * i + 1)) ∧
    Wins (down (R := ℚ) (fun i => 2 * i)) := by
  obtain ⟨_, mid, high, trunc, _⟩ := extra_bit ℚ
  refine ⟨(nearest_iff _).mpr ?_, mid.no_win, high, trunc⟩
  intro n
  exact ⟨n * n, by nlinarith, Or.inl (by simp [fewer, Nat.sqrt_eq])⟩

end BranchPrecisionExamples
