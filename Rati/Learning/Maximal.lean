/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductMoments
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith

/-!
# A finite maximal inequality for independent sums

Prove Doob's L² bound by a deterministic inequality with a predictable
gain term. The latter has zero expectation by one-coordinate resampling.
No filtration or measure space is needed.
-/

namespace Rati.Learning.ProbDist

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

section Resample

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, Fintype (Y i)]

/-- Factor the mean of a product when one factor ignores the coordinate
used by the other. -/
theorem expect_pi_mul_other (p : ∀ i, ProbDist (Y i) R) (i : ι)
    (f : (∀ j, Y j) → R) (g : Y i → R)
    (hf : ∀ x y, f (Function.update x i y) = f x) :
    (pi p).expect (fun x => f x * g (x i)) = (pi p).expect f * (p i).expect g := by
  let e : ((∀ j, Y j) × Y i) ≃ ((∀ j, Y j) × Y i) :=
    Function.Involutive.toPerm (fun z => (Function.update z.1 i z.2, z.1 i))
      (by rintro ⟨x, y⟩; simp)
  have hu (x : ∀ j, Y j) (y : Y i) :
      pi p (Function.update x i y) * p i (x i) = pi p x * p i y := by
    rw [pi_apply, pi_apply, ← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ (fun j => p j (x j)) (mem_univ i), Function.update_self]
    have he : ∏ j ∈ univ.erase i, p j (Function.update x i y j) =
        ∏ j ∈ univ.erase i, p j (x j) := by
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [he]
    ring
  let F (z : (∀ j, Y j) × Y i) := pi p z.1 * p i z.2 * (f z.1 * g (z.1 i))
  have he := Equiv.sum_comp e F
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  have h₁ (x : ∀ j, Y j) (y : Y i) : F (e (x, y)) = pi p x * f x * (p i y * g y) := by
    change pi p (Function.update x i y) * p i (x i) *
      (f (Function.update x i y) * g (Function.update x i y i)) = _
    rw [hu, hf, Function.update_self]
    ring
  have h₂ (x : ∀ j, Y j) (y : Y i) : F (x, y) = pi p x * (f x * g (x i)) * p i y := by
    unfold F
    dsimp
    ring
  simp_rw [h₁, h₂, ← mul_sum, (p i).sum_eq_one, mul_one, ← sum_mul] at he
  exact he.symm

end Resample

namespace PartialSums

def value (z : ℕ → R) (n : ℕ) := ∑ i ∈ range n, z i

def peak (z : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => max (peak z n) |value z (n + 1)|

theorem value_le (z : ℕ → R) (n : ℕ) : |value z n| ≤ peak z n := by
  cases n
  · simp [value, peak]
  · rw [peak]
    exact le_max_right _ _

theorem peak_nonneg (z : ℕ → R) (n : ℕ) : 0 ≤ peak z n :=
  (abs_nonneg _).trans (value_le z n)

omit [IsStrictOrderedRing R] in
theorem peak_mono (z : ℕ → R) : Monotone (peak z) :=
  monotone_nat_of_le_succ fun n => by rw [peak]; exact le_max_left _ _

theorem peak_le {z : ℕ → R} {n : ℕ} {b : R} (h : ∀ k ≤ n, |value z k| ≤ b) :
    peak z n ≤ b := by
  induction n with
  | zero => simpa [value, peak] using h 0 le_rfl
  | succ n ih => exact max_le (ih fun k hk => h k (by omega)) (h _ le_rfl)

theorem peak_eq_value (z : ℕ → R) (n : ℕ) :
    ∃ k ≤ n, peak z n = |value z k| := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp [peak, value]⟩
  | succ n ih =>
    rw [peak]
    rcases le_total (peak z n) |value z (n+1)| with h | h
    · exact ⟨_, le_rfl, max_eq_right h⟩
    obtain ⟨k, hk, he⟩ := ih
    exact ⟨k, Nat.le_succ_of_le hk, (max_eq_left h).trans he⟩

/-- Summation by parts controls all nondecreasing nonnegative weights
on the same path by the same maximum. -/
theorem reweight (z f : ℕ → R) (hf : Monotone f) (h₀ : 0 ≤ f 0) (n : ℕ) :
    |∑ i ∈ range n, f i * z i| ≤ 2 * f (n-1) * peak z n := by
  have he := sum_range_by_parts f z n
  simp only [smul_eq_mul] at he
  rw [he]
  refine (abs_sub _ _).trans ?_
  have hj : |∑ i ∈ range (n-1), (f (i+1) - f i) * value z (i+1)| ≤
      (f (n-1) - f 0) * peak z n := by
    rw [← sum_range_sub f, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
    have hm := sub_nonneg.mpr (hf (Nat.le_succ i))
    rw [abs_mul, abs_of_nonneg hm]
    have hu := mem_range.mp hi
    exact mul_le_mul_of_nonneg_left ((value_le z _).trans (peak_mono z (by omega))) hm
  have hp := h₀.trans (hf (Nat.zero_le (n-1)))
  rw [abs_mul, abs_of_nonneg hp]
  refine (add_le_add (mul_le_mul_of_nonneg_left (value_le z n) hp) hj).trans ?_
  linarith [mul_nonneg h₀ (peak_nonneg z n)]

def position (z : ℕ → R) (i : ℕ) :=
  if 0 ≤ value z i then peak z i else -peak z i

def gain (z : ℕ → R) (n : ℕ) := ∑ i ∈ range n, position z i * z i

theorem pathwise (z : ℕ → R) (n : ℕ) :
    peak z n ^ 2 ≤ 2 * peak z n * |value z n| - 2 * gain z n := by
  induction n with
  | zero => simp [gain, peak, value]
  | succ n ih =>
    have hp := peak_nonneg z n
    have hv : value z (n + 1) = value z n + z n := sum_range_succ _ _
    have hh : peak z n * |value z n| + position z n * z n ≤ peak z n * |value z (n+1)| := by
      rw [position]
      split_ifs with h
      · rw [abs_of_nonneg h, ← mul_add, ← hv]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) hp
      · rw [abs_of_neg (not_le.mp h), neg_mul, ← mul_neg, ← mul_add, ← neg_add, ← hv]
        exact mul_le_mul_of_nonneg_left (neg_le_abs _) hp
    rw [show gain z (n+1) = gain z n + position z n * z n from sum_range_succ _ _,
      peak]
    rcases le_total |value z (n + 1)| (peak z n) with h | h
    · rw [max_eq_left h]
      linarith
    · rw [max_eq_right h]
      linarith [sq_nonneg (peak z n - |value z (n+1)|)]

theorem pathwise_square (z : ℕ → R) (n : ℕ) :
    peak z n ^ 2 ≤ 4 * value z n ^ 2 - 4 * gain z n := by
  linarith [pathwise z n, sq_nonneg (peak z n - 2 * |value z n|), sq_abs (value z n)]

omit [IsStrictOrderedRing R] in
theorem position_congr {x y : ℕ → R} {n : ℕ} (h : ∀ i < n, x i = y i) :
    position x n = position y n := by
  have hv (k : ℕ) (hk : k ≤ n) : value x k = value y k :=
    sum_congr rfl fun i hi => h i (lt_of_lt_of_le (mem_range.mp hi) hk)
  have hp (k : ℕ) (hk : k ≤ n) : peak x k = peak y k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [peak, peak, hv _ hk, ih (by omega)]
  rw [position, position, hv _ le_rfl, hp _ le_rfl]

variable {n : ℕ} {Y : Fin n → Type*} [∀ i, Fintype (Y i)]
    (p : ∀ i, ProbDist (Y i) R) (f : ∀ i, Y i → R)
    (h : ∀ i, (p i).expect (f i) = 0)
    (z : (∀ i, Y i) → ℕ → R) (hz : ∀ x (i : Fin n), z x i = f i (x i))

include h hz

theorem expect_gain : (pi p).expect (fun x => gain (z x) n) = 0 := by
  have he (x : ∀ i, Y i) : gain (z x) n =
      ∑ i : Fin n, position (z x) i * f i (x i) := by
    simp_rw [← hz x]
    exact (Fin.sum_univ_eq_sum_range (fun j => position (z x) j * z x j) n).symm
  simp_rw [he, expect_sum]
  refine sum_eq_zero fun i _ => ?_
  have hi (x : ∀ j, Y j) (y : Y i) :
      position (z (Function.update x i y)) i = position (z x) i := by
    apply position_congr
    intro j hj
    let k : Fin n := ⟨j, hj.trans i.isLt⟩
    have hk : k ≠ i := ne_of_lt hj
    change z _ k = z _ k
    rw [hz, hz, Function.update_of_ne hk]
  rw [expect_pi_mul_other p i (fun x => position (z x) i) (f i) hi, h, mul_zero]

/-- For independent centered increments, the expected squared maximum
absolute partial sum is at most four times the sum of the variances.
Only the first n terms of the sequence z matter. -/
theorem expect_peak_sq :
    (pi p).expect (fun x => peak (z x) n ^ 2) ≤
      4 * ∑ i, (p i).expect (fun y => f i y ^ 2) := by
  have e (x : ∀ i, Y i) : value (z x) n = ∑ i : Fin n, f i (x i) := by
    simp_rw [← hz x]
    exact (Fin.sum_univ_eq_sum_range (z x) n).symm
  refine ((pi p).expect_mono (fun x => pathwise_square (z x) n)).trans_eq ?_
  simp_rw [e]
  rw [expect_sub, expect_const_mul, expect_const_mul, expect_gain p f h z hz,
    expect_pi_sum_sq p f h, mul_zero, sub_zero]

end PartialSums
end Rati.Learning.ProbDist
