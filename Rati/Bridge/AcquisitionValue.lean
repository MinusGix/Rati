/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact certificates for forecasts of acquisition gains

Each observation gives features and a signed target, for example the
utility difference between buying and passing. The equations certify the
regularized training objective. They make no prediction about transfer.
The executable check below clears one common denominator and evaluates
the residuals once, without constructing a Gram matrix.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionValue

open Finset

section Rational

variable {I J : Type} [Fintype I] [Fintype J] (x : I → J → ℚ)
  (y : I → ℚ) (m : ℚ) (penalty : J → ℚ) (w v : J → ℚ)

def predict (i : I) := ∑ j, x i j * w j

def loss := m * (∑ i, (predict x w i - y i)^2) + ∑ j, penalty j * (w j)^2

def Normal : Prop :=
  ∀ j, m * (∑ i, x i j * (predict x w i - y i)) + penalty j * w j = 0

private theorem cross (ok : Normal x y m penalty w) :
    m * (∑ i, (predict x w i - y i) * (predict x v i - predict x w i)) +
      ∑ j, penalty j * w j * (v j - w j) = 0 := by
  have h (r : I → ℚ) :
      m * (∑ i, r i * (predict x v i - predict x w i)) =
        ∑ j, (m * (∑ i, x i j * r i)) * (v j - w j) := by
    simp only [predict, ← sum_sub_distrib, ← mul_sub, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h, ← sum_add_distrib]
  exact sum_eq_zero fun j _ => by rw [← add_mul, ok, zero_mul]

/-- Exact excess over a solution of the normal equations. Neither a
rank hypothesis nor a penalty on the intercept is required. -/
theorem excess (ok : Normal x y m penalty w) :
    loss x y m penalty v - loss x y m penalty w =
      m * (∑ i, (predict x v i - predict x w i)^2) +
        ∑ j, penalty j * (v j - w j)^2 := by
  have fit : (∑ i, (predict x v i - y i)^2) = (∑ i, (predict x w i - y i)^2) +
      (∑ i, (predict x v i - predict x w i)^2) +
        2 * ∑ i, (predict x w i - y i) * (predict x v i - predict x w i) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have reg : (∑ j, penalty j * (v j)^2) = (∑ j, penalty j * (w j)^2) +
      (∑ j, penalty j * (v j - w j)^2) + 2 * ∑ j, penalty j * w j * (v j - w j) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [loss, loss, fit, reg]
  linarith only [cross x y m penalty w v ok]

theorem optimal (ok : Normal x y m penalty w) (hm : 0 ≤ m) (hp : ∀ j, 0 ≤ penalty j) :
    loss x y m penalty w ≤ loss x y m penalty v := by
  rw [← sub_nonneg, excess _ _ _ _ _ _ ok]
  exact add_nonneg (mul_nonneg hm (sum_nonneg fun _ _ => sq_nonneg _))
    (sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _))

/-- Even a singular fit identifies training predictions and all penalized
coordinates. Unpenalized directions can tie only in the sample nullspace. -/
theorem tie_iff (ok : Normal x y m penalty w) (hm : 0 < m) (hp : ∀ j, 0 ≤ penalty j) :
    loss x y m penalty v = loss x y m penalty w ↔
      (∀ i, predict x v i = predict x w i) ∧ ∀ j, penalty j ≠ 0 → v j = w j := by
  rw [← sub_eq_zero, excess _ _ _ _ _ _ ok,
    add_eq_zero_iff_of_nonneg (mul_nonneg hm.le (sum_nonneg fun _ _ => sq_nonneg _))
      (sum_nonneg fun j _ => mul_nonneg (hp j) (sq_nonneg _)),
    mul_eq_zero, or_iff_right hm.ne',
    sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hp j) (sq_nonneg _))]
  simp [mul_eq_zero, sub_eq_zero, or_iff_not_imp_left]

/-- A single unpenalized coordinate is harmless if it occurs with nonzero
value in at least one row. In particular an intercept needs no penalty. -/
theorem unique (ok : Normal x y m penalty w) (hm : 0 < m) (hp : ∀ j, 0 ≤ penalty j)
    (a : J) (others : ∀ j, j ≠ a → 0 < penalty j) (observed : ∃ i, x i a ≠ 0)
    (tie : loss x y m penalty v = loss x y m penalty w) : v = w := by
  obtain ⟨fit, same⟩ := (tie_iff _ _ _ _ _ _ ok hm hp).mp tie
  obtain ⟨i, hi⟩ := observed
  have rest (j) (ne : j ≠ a) := same j (others j ne).ne'
  funext j
  by_cases h : j = a
  · subst j
    have row := sub_eq_zero.mpr (fit i)
    simp only [predict, ← sum_sub_distrib, ← mul_sub] at row
    rw [sum_eq_single a (fun b _ h => by rw [rest b h, sub_self, mul_zero])
      (by simp)] at row
    exact sub_eq_zero.mp ((mul_eq_zero.mp row).resolve_left hi)
  · exact rest j h

end Rational

section Integer

variable {n d : ℕ} (x : Fin n → Fin d → ℤ) (y : Fin n → ℤ) (m : ℕ)
  (penalty : Fin d → ℕ) (num : Fin d → ℤ) (den : ℕ)

def weights (j : Fin d) : ℚ := num j / (den : ℚ)

/-- Check each coordinate over integers using stored residual numerators.
The work consists of two passes over the design matrix. -/
def check : Bool :=
  let r := Vector.ofFn fun i : Fin n => (∑ j, x i j * num j) - y i * den
  decide (∀ j, (m : ℤ) * (∑ i : Fin n, x i j * r[i.val]) + penalty j * num j = 0)

/-- Clearing the denominator preserves the normal equations exactly. -/
theorem check_iff (hd : 0 < den) :
    check x y m penalty num den = true ↔
      Normal (fun i j => x i j) (fun i => y i) m (fun j => penalty j) (weights num den) := by
  have nz : (den : ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have row (i : Fin n) :
      (((∑ j, x i j * num j) - y i * den : ℤ) : ℚ) =
        (predict (fun i j => x i j) (weights num den) i - y i) * den := by
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum, predict, weights,
      sub_mul, sum_mul, mul_assoc, div_mul_cancel₀ _ nz]
  simp only [check, decide_eq_true_eq, Vector.getElem_ofFn, Normal]
  refine forall_congr' fun j => ?_
  rw [← Int.cast_inj (α := ℚ)]
  conv_rhs => rw [← mul_left_inj' nz]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum, Int.cast_zero,
    row, add_mul, mul_assoc, sum_mul, weights, div_mul_cancel₀ _ nz, zero_mul]

/-- The integer checker suffices for global optimality over rational
alternatives, even those using a different denominator. -/
theorem check_sound (hd : 0 < den) (ok : check x y m penalty num den = true)
    (v : Fin d → ℚ) :
    loss (fun i j => x i j) (fun i => y i) m (fun j => penalty j) (weights num den) ≤
      loss (fun i j => x i j) (fun i => y i) m (fun j => penalty j) v :=
  optimal _ _ _ _ _ _ ((check_iff _ _ _ _ _ _ hd).mp ok)
    (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _)

theorem check_unique (hd : 0 < den) (ok : check x y m penalty num den = true)
    (hm : 0 < m) (a : Fin d) (others : ∀ j, j ≠ a → 0 < penalty j)
    (observed : ∃ i, x i a ≠ 0) (v : Fin d → ℚ)
    (tie : loss (fun i j => x i j) (fun i => y i) m (fun j => penalty j) v =
      loss (fun i j => x i j) (fun i => y i) m (fun j => penalty j) (weights num den)) :
    v = weights num den := by
  obtain ⟨i, hi⟩ := observed
  exact unique _ _ _ _ _ _ ((check_iff _ _ _ _ _ _ hd).mp ok)
    (Nat.cast_pos.mpr hm) (fun _ => Nat.cast_nonneg _) a
    (fun j hj => Nat.cast_pos.mpr (others j hj)) ⟨i, Int.cast_ne_zero.mpr hi⟩ tie

end Integer

end Rati.Bridge.AcquisitionValue
