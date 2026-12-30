/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactTickets

/-!
# Why every finite sublanguage can be priced

The first k tickets and the possibility of no winner among them
all have mass at least 2 to the power minus k. The formula for a
book prices its complete payoff, including the cash component.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Tickets

open BooleanFrontier Announcement
open Announcement.Sublanguage (row pay menus)
open Announcement.Translation (Credit)
open Universal (Centered blockRisk blockRisk_pos)

variable {n k j w : ℕ} {c : ℚ} {F : Finset ℕ} {S : Set ℕ}

def left (k : ℕ) : ℚ := (1/2 : ℚ)^k

theorem left_pos (k) : 0 < left k := by unfold left; positivity

theorem mass (k) : ∑ j ∈ range k, price j = 1 - left k := by
  cases k with
  | zero => simp [left]
  | succ k => exact Rati.Math.sum_half_pow_succ k

theorem large (lt : j < k) : left k ≤ price j :=
  pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1 / 2) (by norm_num) lt

theorem restrict_price (inside : ∀ j ∈ S, j < k) (i : S) :
    row S price i = ∑ j ∈ range k, price j * pay S payout j i := by
  simp [row, pay, payout, inside i i.property]

theorem outside (inside : ∀ j ∈ S, j < k) (le : k ≤ w) :
    pay S payout w = 0 := by
  funext i
  have ne := (lt_of_lt_of_le (inside i.val i.property) le).ne'
  simp [pay, row, payout, ne]

theorem average (inside : ∀ j ∈ S, j < k) (a : Gamble S ℚ) :
    value a (row S price) =
      left k * value a 0 + ∑ j ∈ range k, price j * value a (pay S payout j) := by
  have eq : Universal.value (row S price) a.2 =
      ∑ j ∈ range k, price j * Universal.value (pay S payout j) a.2 := by
    unfold Universal.value Finsupp.sum
    simp only [restrict_price inside, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  change a.1 + Universal.value (row S price) a.2 =
    left k * (a.1 + Universal.value 0 a.2) +
      ∑ j ∈ range k, price j * (a.1 + Universal.value (pay S payout j) a.2)
  rw [eq, Universal.value_zero_left]
  simp only [mul_add, sum_add_distrib, ← sum_mul, mass]
  ring

theorem covers (inside : ∀ j ∈ S, j < k) (a : Gamble S ℚ)
    (low : ∀ w, 0 ≤ value a (pay S payout w)) (w : ℕ) :
    left k * value a (pay S payout w) ≤ value a (row S price) := by
  have cash := low k
  rw [outside inside le_rfl] at cash
  have nn (j : ℕ) (_ : j ∈ range k) :
      0 ≤ price j * value a (pay S payout j) := mul_nonneg (blockRisk_pos j).le (low j)
  rw [average inside]
  rcases lt_or_ge w k with lt | le
  · exact (mul_le_mul_of_nonneg_right (large lt) (low w)).trans
      ((single_le_sum nn (mem_range.mpr lt)).trans
        (le_add_of_nonneg_left (mul_nonneg (left_pos k).le cash)))
  rw [outside inside le]
  exact le_add_of_nonneg_right (sum_nonneg nn)

theorem smaller (inside : ∀ j ∈ S, j < k) (pos : 0 < c) (le : c ≤ left k) :
    Centered Set.univ (pay S payout) (row S price) (c⁻¹ - 1) := by
  rw [centered_iff]
  intro a low w _
  rw [sub_add_cancel, le_inv_mul_iff₀ pos]
  exact (mul_le_mul_of_nonneg_right le (low w trivial)).trans
    (covers inside a (fun _ => low _ trivial) w)

end Tickets

end Rati.LogicalInduction.Compact
