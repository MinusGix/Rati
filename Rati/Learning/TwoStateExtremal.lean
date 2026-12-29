/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateSpacing

/-!
# The sharp family of experiments

The two endpoint weights are √(2r) s each. The k interior weights
are 2s. At each of k + 1 equally spaced priors, two consecutive
columns require opposite decisions. Moving to the next prior
reverses the decision on the intervening column.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

abbrev Outcome (k : ℕ) := Bool ⊕ Fin k

namespace Budget

variable (b : Budget) {k : ℕ}

/-- The entry of the second row at an interior column. -/
def entry (i : Fin k) : ℝ := (2 * i.val + b.edge + 1) * b.scale k ^ 2

theorem pair (i : Fin k) : b.entry i + b.entry i.rev = 2 * b.scale k := by
  unfold entry
  rw [Fin.val_rev, Nat.cast_sub i.isLt]
  push_cast
  linear_combination 2 * b.scale k * b.scale_eq k

theorem total (k : ℕ) : ∑ i : Fin k, b.entry i = k * b.scale k := by
  have h : ∑ i : Fin k, b.entry i.rev = ∑ i : Fin k, b.entry i :=
    Equiv.sum_comp Fin.revPerm b.entry
  have e : ∑ i : Fin k, (b.entry i + b.entry i.rev) = (k : ℝ) * (2 * b.scale k) := by
    simp [pair]
  rw [Finset.sum_add_distrib, h] at e
  linarith

def row (k : ℕ) (x : Bool) : Outcome k → ℝ
  | .inl a => if a = x then b.edge * b.scale k else 0
  | .inr i => if x then b.entry i else b.entry i.rev

theorem row_nonneg (k : ℕ) (x : Bool) (y : Outcome k) : 0 ≤ b.row k x y := by
  have := b.scale_pos k
  have := b.edge_pos
  cases y <;> simp only [row, entry] <;> split <;> positivity

theorem normalized (k : ℕ) (x : Bool) : ∑ y, b.row k x y = 1 := by
  have h : ∑ i : Fin k, b.entry i.rev = ∑ i : Fin k, b.entry i :=
    Equiv.sum_comp Fin.revPerm b.entry
  cases x <;> simp [Fintype.sum_sum_type, row, h, total] <;>
    linarith only [b.scale_eq k]

def experiment (k : ℕ) : Channel Bool (Outcome k) ℝ :=
  ⟨fun x => ⟨b.row k x, b.row_nonneg k x, b.normalized k x⟩⟩

def prior (k i : ℕ) : ℝ := (i + b.edge / 2) * b.scale k

theorem prior_mem {i : ℕ} (hi : i ≤ k) : b.prior k i ∈ Icc 0 1 := by
  have := b.scale_pos k
  have := b.edge_pos
  refine ⟨by unfold prior; positivity, ?_⟩
  rw [prior, ← b.scale_eq k]
  apply mul_le_mul_of_nonneg_right _ (b.scale_pos k).le
  exact add_le_add (by exact_mod_cast hi) (half_le_self b.edge_pos.le)

theorem prior_mono (k : ℕ) : Monotone (b.prior k) := by
  intro i j h
  exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.mpr h) _) (b.scale_pos k).le

theorem line_row (t : ℝ) (y : Outcome k) : line (b.experiment k) t y =
    b.row k false y * t - b.row k true y * (1 - t) := rfl

theorem interior (t : ℝ) (j : Fin k) :
    line (b.experiment k) t (.inr j) = 2 * b.scale k * t - b.entry j := by
  rw [line_row]
  simp only [row, Bool.false_eq_true, ↓reduceIte]
  linear_combination t * b.pair j

theorem first (k : ℕ) :
    line (b.experiment k) (b.prior k 0) (.inl false) = b.value k := by
  simp only [line_row, row, prior, Bool.false_eq_true, ↓reduceIte,
    zero_mul, sub_zero, Nat.cast_zero, zero_add]
  rw [← endpoint]
  ring

theorem last (k : ℕ) :
    line (b.experiment k) (b.prior k k) (.inl true) = -b.value k := by
  simp only [line_row, row, prior, Bool.true_eq_false, ↓reduceIte, zero_mul, zero_sub]
  rw [← endpoint]
  linear_combination b.edge * b.scale k * b.scale_eq k

theorem before_prior (j : Fin k) :
    line (b.experiment k) (b.prior k j.val) (.inr j) = -b.scale k ^ 2 := by
  rw [interior, entry, prior]
  ring

theorem after_prior (j : Fin k) :
    line (b.experiment k) (b.prior k (j.val + 1)) (.inr j) = b.scale k ^ 2 := by
  rw [interior, entry, prior]
  push_cast
  ring

end Budget

end Rati.Learning.Channel.TwoState.Storage
