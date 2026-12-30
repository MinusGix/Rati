/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixedBudget

/-!
# Earlier positions on dates with two precise readings

Keep the weights of the overlap calendar only on the dates that
require it. A past order from one of those dates receives at least
one full discount on the part of its support still open today.
The two permanent marks have room for the approximation allowance.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Calendar Existence Adaptive Reader Finset

open Horizon (scale scale_pos)

variable {g h : ℕ → ℕ} {K n i : ℕ} {P Q : Prices} {l r : Team h} {T : Trader Claim ℚ}

theorem opening_credit (ok : Funded P T) (cap : Maxed P T i)
    {z : Claim → ℚ} (fits : ∀ j, 0 ≤ z j ∧ z j ≤ weight g K i j) :
    value z (∑ d ∈ range i, T d) ≤ 14 := by
  cases i with
  | zero => norm_num
  | succ d =>
    have high := credit ok (Nat.le_succ d) fits
    change value z (holdings T d) ≤ 14
    linarith only [high, cap.2]

theorem carry_high (ok : Funded P T) (cap : Maxed P T n) (g : ℕ → ℕ) (K : ℕ) :
    carry g K T n ≤ 14 :=
  opening_credit ok cap fun j => ⟨(weight_unit g K n j).1, le_rfl⟩

theorem closing_credit (ok : Funded P T) (cap : Maxed P T (n + 1)) (g : ℕ → ℕ) (K : ℕ) :
    exposure g K T n ≤ 14 := by
  have high := credit ok (le_refl n) fun j => ⟨(weight_unit g K n j).1, le_rfl⟩
  unfold exposure
  linarith only [high, cap.2]

theorem debit (ok : Funded P T) (cap : Maxed P T (i + 1)) (low : -2048 ≤ exposure g K T i)
    {z : Claim → ℚ} (fits : ∀ j, 0 ≤ z j ∧ z j ≤ weight g K i j) :
    -2062 ≤ value z (holdings T i) := by
  have high := credit (h := g) (K := K) ok (le_refl i) (p := weight g K i - z)
    (fun j => ⟨sub_nonneg.mpr (fits j).2, sub_le_self _ (fits j).1⟩)
  rw [value_sub_left] at high
  unfold exposure at low
  linarith only [high, cap.2, low]

/-- Only the listing constraint on this particular earlier date is needed. -/
theorem old_order (lt : i < n) (listed : ∀ j, g i < j → T i (some j) = 0)
    (ok : Funded P T) (before : Maxed P T i) (after : Maxed P T (i + 1))
    (low : -2048 ≤ exposure g K T i) :
    -(2076 * scale (K + 1)) ≤ value (weight g K n) (T i) := by
  obtain ⟨p, fits, eq⟩ := discount_order g K lt (T i) listed
  have opening := opening_credit ok before fits
  have closing := debit ok after low fits
  rw [holdings, sum_range_succ, value_add] at closing
  have small : -2076 ≤ value p (T i) := by linarith only [opening, closing]
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left small (scale_pos (K+1)).le]

/-- At most K dates can incur this charge, regardless of how long ago
they occurred. -/
def charge (g : ℕ → ℕ) (K n i : ℕ) : ℚ :=
  if n ≤ g i then 4152 * scale (K + 1) else 0

theorem charge_nonneg (g : ℕ → ℕ) (K n i : ℕ) : 0 ≤ charge g K n i := by
  unfold charge
  split
  · exact mul_nonneg (by norm_num) (scale_pos _).le
  exact le_rfl

theorem charges (cap : Bounded g K) (n : ℕ) : ∑ i ∈ range n, charge g K n i ≤ 130 := by
  simp only [charge, ← sum_filter, sum_const, nsmul_eq_mul]
  have card : ((prior g n n).card : ℚ) ≤ K := by exact_mod_cast cap n
  unfold prior at card
  linarith only [mul_le_mul_of_nonneg_right card (scale_pos (K + 1)).le, small K]

theorem listed_late (after : g i < n) (listed : ∀ j, g i < j → T i (some j) = 0)
    (K : ℕ) : value (weight g K n) (T i) = 0 := by
  have eq : value (weight g K n) (T i) = value 0 (T i) := by
    apply value_congr
    rintro (_ | j) mem
    · rfl
    have le := le_of_not_gt fun late => Finsupp.mem_support_iff.mp mem (listed j late)
    simp [weight, (le.trans_lt after).not_ge]
  simpa [value, Finsupp.sum] using eq

theorem earlier_debit (lt : i < n) (listed : ∀ j, g i < j → T i (some j) = 0)
    (ok : Funded P T) (before : Maxed P T i) (after : Maxed P T (i + 1))
    (low : -2048 ≤ exposure g K T i) :
    -charge g K n i / 2 ≤ value (weight g K n) (T i) := by
  by_cases h : n ≤ g i
  · rw [charge, ite_eq_left h]
    linarith only [old_order lt listed ok before after low]
  rw [listed_late (lt_of_not_ge h) listed K, charge, ite_eq_right h]
  norm_num

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed
