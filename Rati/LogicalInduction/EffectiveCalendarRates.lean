/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerHorizonBooks

/-!
# Overlap of advance trading dates

At date `n` every copy through `h n` can be traded. A claim loses
weight only when it was available on a previous date. The number of
such dates still touching the unresolved tail is the key parameter.
There is no bound on how far an individual date may reach.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Calendar

open Finset
open Horizon (scale scale_pos scale_le)

/-- A common bound on the number of earlier dates that could have
traded any of the copies still unresolved today. -/
def Overlap (h : ℕ → ℕ) : Prop :=
  ∃ K : ℕ, ∀ n, ((range n).filter fun i => n ≤ h i).card ≤ K

/-- Each date has its own last tradable copy. -/
def Listed (h : ℕ → ℕ) (T : Trader Claim ℚ) : Prop :=
  ∀ n j, h n < j → T n (some j) = 0

/-- Dates before `n` on which copy `j` was listed. -/
def prior (h : ℕ → ℕ) (n j : ℕ) := (range n).filter fun i => j ≤ h i

abbrev Bounded (h : ℕ → ℕ) (K : ℕ) := ∀ n, (prior h n n).card ≤ K

/-- Each earlier trading date discounts by the factor `scale (K+1)`. -/
def level (h : ℕ → ℕ) (K n j : ℕ) := (K + 1) * (prior h n j).card

def weight (h : ℕ → ℕ) (K n : ℕ) : Claim → ℚ
  | none => 0
  | some j => if n ≤ j then scale (level h K n j) else 0

variable {h : ℕ → ℕ} {K i n j : ℕ}

theorem prior_mono (le : n ≤ j) : prior h n j ⊆ prior h n n := by
  intro t ht
  obtain ⟨mem, late⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨mem, le.trans late⟩

theorem prior_grows (lt : i < n) (listed : j ≤ h i) :
    (prior h i j).card < (prior h n j).card := by
  apply card_lt_card
  refine ⟨fun t ht => ?_, fun rev => ?_⟩
  · obtain ⟨mem, avail⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lt), avail⟩
  have self : i ∈ prior h n j := mem_filter.mpr ⟨mem_range.mpr lt, listed⟩
  exact (lt_irrefl i) (mem_range.mp (mem_filter.mp (rev self)).1)

theorem weight_unit (h : ℕ → ℕ) (K n : ℕ) (j : Claim) :
    0 ≤ weight h K n j ∧ weight h K n j ≤ 1 := by
  cases j with
  | none => exact ⟨le_rfl, zero_le_one⟩
  | some j =>
    rw [weight]
    split
    · exact ⟨(scale_pos _).le, scale_le _⟩
    exact ⟨le_rfl, zero_le_one⟩

theorem weight_low (bound : Bounded h K) (unresolved : n ≤ j) :
    scale ((K + 1) * K) ≤ weight h K n (some j) := by
  rw [weight, ite_eq_left unresolved]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.mul_le_mul_left _ ((card_le_card (prior_mono unresolved)).trans (bound n)))

/-- Relative to the last published weight on an earlier date,
today's weight has already fallen by at least one full factor. -/
theorem discount (lt : i < n) (listed : j ≤ h i) :
    weight h K n (some j) ≤ scale (K + 1) * weight h K i (some j) := by
  by_cases late : n ≤ j
  · rw [weight, ite_eq_left late, weight, ite_eq_left (lt.le.trans late)]
    unfold scale
    rw [← pow_add]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold level
    rw [add_comm, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (prior_grows lt listed)
  rw [weight, ite_eq_right late]
  exact mul_nonneg (scale_pos _).le (weight_unit _ _ _ _).1

/-- Even if all `K` dates contribute, their total factor is small. -/
theorem small (K : ℕ) : (K : ℚ) * scale (K + 1) ≤ 1 / 32 := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    have step (i) : scale (i + 1) = scale i / 8 := by
      unfold scale
      rw [pow_succ]
      ring
    rw [Nat.cast_succ, step (K + 1)]
    have low : scale (K + 1) ≤ 1 / 8 := by rw [step]; linarith [scale_le K]
    linarith only [ih, low]

end Rati.LogicalInduction.Universal.Effective.Corner.Calendar
