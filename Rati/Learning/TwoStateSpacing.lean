/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateCells

/-!
# Bin spacing with a restriction on randomization

Write r for the required probability of a preferred label. The
two endpoints use a different spacing from the interior. Their
loss is at most half the squared distance, while rounding a
split in the interior may multiply that bound by 2r.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

structure Budget where
  r : ℝ
  half : 1 / 2 ≤ r
  one : r ≤ 1

namespace Budget

variable (b : Budget)

theorem pos : 0 < b.r := lt_of_lt_of_le (by norm_num) b.half

def edge := √(2 * b.r)

theorem edge_pos : 0 < b.edge := Real.sqrt_pos_of_pos (mul_pos (by norm_num) b.pos)

theorem edge_sq : b.edge ^ 2 = 2 * b.r :=
  Real.sq_sqrt (mul_nonneg (by norm_num) b.pos.le)

def scale (k : ℕ) := 1 / (k + b.edge)

theorem scale_pos (k : ℕ) : 0 < b.scale k := by
  have := b.edge_pos
  unfold scale
  positivity

theorem scale_eq (k : ℕ) : (k + b.edge) * b.scale k = 1 := by
  have := b.edge_pos
  exact mul_one_div_cancel (by positivity)

/-- For k+1 labels. -/
def value (k : ℕ) := b.r * b.scale k ^ 2

theorem value_pos (k : ℕ) : 0 < b.value k :=
  mul_pos b.pos (sq_pos_of_pos (b.scale_pos k))

theorem value_eq (k : ℕ) : b.value k = b.r / (k + √(2 * b.r)) ^ 2 := by
  rw [value, scale, edge, div_pow, one_pow, mul_one_div]

theorem endpoint (k : ℕ) : (b.edge * b.scale k) ^ 2 / 2 = b.value k := by
  rw [mul_pow, edge_sq, value]
  ring

/-- The k interior tests are at these positions for 0 ≤ i < k. -/
def mark (k i : ℕ) := (b.edge + 1 + 2 * i) * b.scale k

theorem separated (k : ℕ) {i j : ℕ} (lt : i < j) :
    b.mark k i + 2 * b.scale k ≤ b.mark k j := by
  have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
  unfold mark
  linarith only [mul_le_mul_of_nonneg_right h (b.scale_pos k).le]

theorem cover (k : ℕ) (x : ℝ) :
    x ≤ b.edge * b.scale k ∨ 2 - x ≤ b.edge * b.scale k ∨
      ∃ i < k, |x - b.mark k i| ≤ b.scale k := by
  by_cases a : x ≤ b.edge * b.scale k
  · exact Or.inl a
  by_cases c : 2 - x ≤ b.edge * b.scale k
  · exact Or.inr (Or.inl c)
  have v := b.scale_pos k
  have p : 0 < 2 * b.scale k := by positivity
  let z := (x - b.edge * b.scale k) / (2 * b.scale k)
  have f : 0 ≤ z := div_nonneg (sub_nonneg.mpr (le_of_not_ge a)) p.le
  have u : z < k := (div_lt_iff₀ p).mpr (by linarith only [c, b.scale_eq k])
  refine Or.inr (Or.inr ⟨⌊z⌋₊, (Nat.floor_lt f).mpr u, ?_⟩)
  have h := (le_div_iff₀ p).mp (Nat.floor_le f)
  have g := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one z)
  rw [mark, abs_le]
  constructor <;> linarith only [h, g]

/-- A set of available coin biases can round each split with a
factor of at most 2r on either outcome. -/
def Rounds (A : Set ℝ) :=
  ∀ p ∈ Icc (0 : ℝ) 1, ∃ q ∈ A, q ∈ Icc (0 : ℝ) 1 ∧
    q ≤ 2 * b.r * p ∧ 1 - q ≤ 2 * b.r * (1 - p)

def allowed (b : Budget) : Set ℝ := {q | q ≤ 1 - b.r ∨ b.r ≤ q}

theorem rounds : b.Rounds b.allowed := by
  intro p hp
  have a := b.half
  have c := b.one
  by_cases h : p ≤ 1 / 2
  · refine ⟨min p (1 - b.r), Or.inl (min_le_right _ _),
      ⟨le_min hp.1 (sub_nonneg.mpr c), (min_le_left _ _).trans hp.2⟩, ?_, ?_⟩
    · exact (min_le_left _ _).trans (le_mul_of_one_le_left hp.1 (by linarith))
    rcases le_total p (1 - b.r) with e | e
    · rw [min_eq_left e]
      exact le_mul_of_one_le_left (sub_nonneg.mpr hp.2) (by linarith)
    rw [min_eq_right e]
    nlinarith only [mul_le_mul_of_nonneg_left h b.pos.le]
  refine ⟨max p b.r, Or.inr (le_max_right _ _), ⟨hp.1.trans (le_max_left _ _),
    max_le hp.2 c⟩, ?_, ?_⟩
  · exact max_le (le_mul_of_one_le_left hp.1 (by linarith))
      (by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge h) b.pos.le])
  exact (sub_le_sub_left (le_max_left _ _) _).trans
    (le_mul_of_one_le_left (sub_nonneg.mpr hp.2) (by linarith))

end Budget

end Rati.Learning.Channel.TwoState.Storage
