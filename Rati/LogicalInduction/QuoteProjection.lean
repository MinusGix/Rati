/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.QuoteAverage
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The zero-tolerance average approaches the Euclidean projection

A supporting normal at a feasible price vector certifies that it is the
unique closest vector in squared Euclidean distance. Both blending rules
approach this vector at a uniform rate in squared distance. The argument
concerns the returned prices. Different row weights can represent the same
prices, and a closest vector for uniform distance can be different.
-/

public section

namespace Rati.LogicalInduction.QuoteDescent

open Finset

variable {m k : ℕ} (rule : Blend) (A : Fin (m + 1) → Fin (k + 1) → ℚ)
    (v p q : Fin (k + 1) → ℚ)

/-- The displacement from p to v makes an obtuse or right angle with
every displacement from p to a listed row. -/
@[expose] def Supports : Prop :=
  ∀ i, ∑ j, (v j - p j) * (A i j - p j) ≤ 0

private theorem weighted_score (u : Fin (k + 1) → ℚ) {w : Fin (m + 1) → ℚ}
    (rep : ∀ j, q j = ∑ i, w i * A i j) :
    ∑ j, u j * q j = ∑ i, w i * score A u i := by
  simp only [rep, score, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem upper {w f : Fin (m + 1) → ℚ} {c : ℚ} (hw : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (le : ∀ i, f i ≤ c) : ∑ i, w i * f i ≤ c := by
  calc
    _ ≤ ∑ i, w i * c := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (hw i)
    _ = c := by rw [← sum_mul, one, one_mul]

/-- Checking the normal on rows suffices for every mixture. -/
theorem supports_mixture (normal : Supports A v p)
    (other : ∃ w : Fin (m + 1) → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, q j = ∑ i, w i * A i j) :
    ∑ j, (v j - p j) * (q j - p j) ≤ 0 := by
  obtain ⟨w, hw, one, rep⟩ := other
  simp only [mul_sub, sum_sub_distrib, sub_nonpos]
  rw [weighted_score A q _ rep]
  exact upper hw one fun i => by
    simpa only [score, mul_sub, sum_sub_distrib, sub_nonpos] using normal i

/-- If p is feasible, the supporting normal certifies optimality with a
squared-distance lower bound on the loss of any other feasible quote. -/
theorem projection_gap (normal : Supports A v p)
    (other : ∃ w : Fin (m + 1) → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, q j = ∑ i, w i * A i j) :
    energy (fun j => v j - p j) + energy (fun j => q j - p j) ≤
      energy (fun j => v j - q j) := by
  have expand : energy (fun j => v j - q j) =
      energy (fun j => v j - p j) + energy (fun j => q j - p j) -
        2 * ∑ j, (v j - p j) * (q j - p j) := by
    unfold energy
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [expand, supports_mixture A v p q normal other]

theorem projection_unique (normal : Supports A v p)
    (other : ∃ w : Fin (m + 1) → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, q j = ∑ i, w i * A i j)
    (le : energy (fun j => v j - q j) ≤ energy (fun j => v j - p j)) : q = p := by
  have zero : energy (fun j => q j - p j) ≤ 0 := by
    linarith only [le, projection_gap A v p q normal other]
  funext j
  have coord : (q j - p j) ^ 2 ≤ energy (fun i => q i - p i) :=
    single_le_sum (fun i _ => sq_nonneg (q i - p i)) (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (coord.trans zero) (sq_nonneg _)))

/-- Subtracting t times the supporting normal can only decrease the
inner product with the correction p − prediction. The original product
is at most one because the prediction uses only rows within one of peak. -/
private theorem correction (rows : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (prices : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (mix : ∃ w : Fin (m + 1) → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, p j = ∑ i, w i * A i j)
    (normal : Supports A v p) (u : Fin (k + 1) → ℚ) (t : ℕ) :
    (∑ j, (u j - (t : ℚ) * (v j - p j)) * (p j - prediction rule A u j) ≤ 1) ∧
      ∀ j, |p j - prediction rule A u j| ≤ 1 := by
  obtain ⟨a, ha, total, rep⟩ := mix
  obtain ⟨w, hw, one, pred, supp⟩ := mixture rule A u
  have top : ∑ j, u j * p j ≤ peak A u := by
    rw [weighted_score A p _ rep]
    exact upper ha total (score_le_peak A u)
  have near : peak A u - 1 ≤ ∑ j, u j * prediction rule A u j := by
    rw [weighted_score A _ _ pred]
    calc
      _ = ∑ i, w i * (peak A u - 1) := by rw [← sum_mul, one, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => by
        rcases (hw i).eq_or_lt with z | pos
        · rw [← z, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (supp i pos) pos.le
  constructor
  · have sign := supports_mixture A v p _ normal ⟨w, hw, one, pred⟩
    have nonpos := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg t) sign
    have eq :
        ∑ j, (u j - (t : ℚ) * (v j - p j)) * (p j - prediction rule A u j) =
        (∑ j, u j * p j) - (∑ j, u j * prediction rule A u j) +
          (t : ℚ) * ∑ j, (v j - p j) * (prediction rule A u j - p j) := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    linarith only [top, near, nonpos, eq]
  · intro j
    have lo : 0 ≤ ∑ i, w i * A i j :=
      sum_nonneg fun i _ => mul_nonneg (hw i) (rows i j).1
    have hi : ∑ i, w i * A i j ≤ 1 := upper hw one fun i => (rows i j).2
    rw [pred j, abs_le]
    constructor <;> linarith only [lo, hi, (prices j).1, (prices j).2]

private theorem increment {e r : Fin (k + 1) → ℚ}
    (inner : ∑ j, e j * r j ≤ 1) (bound : ∀ j, |r j| ≤ 1) :
    energy (fun j => e j + r j) ≤ energy e + (((k + 1 : ℕ) : ℚ) + 2) := by
  have small : energy r ≤ ((k + 1 : ℕ) : ℚ) := by
    calc
      _ ≤ ∑ _ : Fin (k + 1), (1 : ℚ) := sum_le_sum fun j _ => by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (bound j) 2
      _ = _ := by simp
  have eq : energy (fun j => e j + r j) = energy e + 2 * (∑ j, e j * r j) + energy r := by
    unfold energy
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  linarith only [inner, small, eq]

/-- For either blending rule and unrestricted candidate quotes v, the
mean prediction at zero tolerance is within squared distance (k+3)/T
of a feasible p with the supporting-normal certificate. -/
theorem projection_rate (rows : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (prices : ∀ j, 0 ≤ p j ∧ p j ≤ 1)
    (mix : ∃ w : Fin (m + 1) → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ j, p j = ∑ i, w i * A i j)
    (normal : Supports A v p) (T : ℕ) (pos : 0 < T) :
    energy (fun j => average rule A v 0 T j - p j) ≤
      (((k + 1 : ℕ) : ℚ) + 2) / (T : ℚ) := by
  let u := state (step rule A v 0)
  let e := fun (t : ℕ) j => u t j - (t : ℚ) * (v j - p j)
  have update (t : ℕ) :
      e (t + 1) = fun j => e t j + (p j - prediction rule A (u t) j) := by
    funext j
    unfold e
    rw [show u (t + 1) j = u t j + step rule A v 0 (u t) j from rfl, Nat.cast_succ, step]
    ring
  have cumulative (t : ℕ) :
      energy (e t) ≤ (t : ℚ) * (((k + 1 : ℕ) : ℚ) + 2) := by
    induction t with
    | zero => simp [e, u, energy, state]
    | succ t ih =>
      rw [update, Nat.cast_succ, add_mul, one_mul]
      obtain ⟨inner, bound⟩ := correction rule A v p rows prices mix normal (u t) t
      exact (increment (e := e t) inner bound).trans (add_le_add ih le_rfl)
  have ht : (0 : ℚ) < T := Nat.cast_pos.mpr pos
  have residual (j) : e T j = (T : ℚ) * (p j - average rule A v 0 T j) := by
    have sum (n) : e n j = ∑ t ∈ range n, (p j - prediction rule A (u t) j) := by
      induction n with
      | zero => simp [e, u, state]
      | succ n ih => simp only [update, sum_range_succ, ih]
    rw [sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, average, mul_sub,
      mul_div_cancel₀ _ ht.ne']
  have identity : energy (e T) =
      (T : ℚ) ^ 2 * energy (fun j => average rule A v 0 T j - p j) := by
    unfold energy
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [residual, mul_pow]
    ring
  rw [le_div_iff₀ ht, mul_comm]
  apply le_of_mul_le_mul_left _ ht
  rw [← mul_assoc, ← pow_two, ← identity]
  exact cumulative T

end Rati.LogicalInduction.QuoteDescent
