/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRecallRule

/-!
# Solvency even at arbitrary quotes

Each closed round loses at most the drop in the stake. The open
position by itself risks at most a quarter of the current stake.
These estimates apply to arbitrary rational prices.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Recall

open Announcement Announcement.Branch
open Game (Strategy)

variable {P Q R S : Market Unit ℚ} {U : Set ℕ} {z : Strategy Unit}
  {J : Library Unit} {k n t : ℕ} {p : Unit → ℚ} {x : (Unit → ℚ) → ℚ}

theorem positive (p) : 0 ≤ gate p := le_max_left ..

theorem below (p) : gate p ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (mul_nonneg (by norm_num) (abs_nonneg _)))

theorem controls (p) : gate p * |p () - 1/2| ≤ (1 - gate p) / 2 := by
  rcases le_total (1 - 2 * |p () - 1/2|) 0 with le | le
  · rw [gate, max_eq_left le, zero_mul]
    norm_num
  have bound := mul_le_of_le_one_left (abs_nonneg (p () - 1/2)) (below p)
  have eq : gate p = 1 - 2 * |p () - 1/2| := max_eq_right le
  linarith only [bound, eq]

theorem held (P : Market Unit ℚ) (k) : 0 ≤ stake P k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => exact mul_nonneg ih (positive _)

theorem one_round (p r : Unit → ℚ) (w : Bool) :
    gate r - 1 ≤ side p * (pay w () - p ()) - gate r * side p * (pay w () - r ()) := by
  let e := (1 - gate r) * (pay w () - 1/2) + gate r * (r () - 1/2)
  have half : |pay w () - 1/2| = 1/2 := by cases w <;> norm_num [pay]
  have b := sub_nonneg.mpr (below r)
  have err : |e| ≤ 1 - gate r := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, half, abs_of_nonneg b, abs_of_nonneg (positive r)]
    linarith only [controls r]
  have loss : e^2 ≤ 1 - gate r := by
    rw [← sq_abs, sq]
    exact (mul_le_of_le_one_right (abs_nonneg _) (err.trans
      (sub_le_self _ (positive r)))).trans err
  have g := sq_nonneg (side p + 2 * e)
  unfold e side at *
  linarith only [loss, g]

theorem open_risk (p : Unit → ℚ) (w : Bool) : -(1/4) ≤ side p * (pay w () - p ()) := by
  have g := sq_nonneg (side p + 2 * (pay w () - 1/2))
  unfold side at *
  cases w <;> norm_num [pay] at * <;> linarith only [g]

theorem even (U : Set ℕ) (P : Market Unit ℚ) (w k) :
    day (trade U) (2 * k) P w =
      stake P k * size U P k * (pay w () - P (2 * k) ()) := by
  rw [day, dayProfit, trade, portfolioProfit_single, opening]

theorem odd (U : Set ℕ) (P : Market Unit ℚ) (w k) :
    day (trade U) (2 * k + 1) P w =
      stake P (k + 1) * (-size U P k) * (pay w () - P (2 * k + 1) ()) := by
  rw [day, dayProfit, trade, portfolioProfit_single, closing]

theorem pair_low (U : Set ℕ) (P : Market Unit ℚ) (w k) :
    stake P (k+1) - stake P k ≤
      day (trade U) (2 * k) P w + day (trade U) (2 * k + 1) P w := by
  rw [even, odd, stake]
  by_cases useIt : k ∈ U
  · simp only [size, ite_eq_left useIt]
    linarith only [mul_le_mul_of_nonneg_left (one_round (P (2 * k)) (P (2 * k + 1)) w)
      (held P k)]
  simp only [size, ite_eq_right useIt, neg_zero, mul_zero, zero_mul, add_zero]
  exact sub_nonpos.mpr (mul_le_of_le_one_right (held P k) (below _))

noncomputable def total (U : Set ℕ) (P : Market Unit ℚ) (w : Bool) (k : ℕ) :=
  ∑ t ∈ range (2 * k), day (trade U) t P w

theorem advance (U : Set ℕ) (P : Market Unit ℚ) (w k) :
    total U P w (k+1) = total U P w k +
      (day (trade U) (2 * k) P w + day (trade U) (2 * k + 1) P w) := by
  unfold total
  rw [show 2 * (k+1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]

theorem paid (U : Set ℕ) (P : Market Unit ℚ) (w k) :
    stake P k - 1 ≤ total U P w k := by
  induction k with
  | zero => simp [stake, total]
  | succ k ih =>
    rw [advance]
    linarith only [ih, pair_low U P w k]

theorem through_close (U : Set ℕ) (P : Market Unit ℚ) (w k) :
    worldProfit P pay (trade U P) w (2 * k + 1) = total U P w (k+1) := by
  rw [total, show 2 * (k+1) = 2 * k + 1 + 1 by omega]
  rfl

theorem funded (U : Set ℕ) : Game.Funded worlds pay (trade U) := by
  intro P t w _
  rcases parity t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [worldProfit, sum_range_succ]
    change -1 ≤ total U P w k + day (trade U) (2 * k) P w
    rw [even]
    by_cases active : k ∈ U
    · simp only [size, ite_eq_left active]
      linarith only [mul_le_mul_of_nonneg_left (open_risk (P (2 * k)) w) (held P k),
        paid U P w k, held P k]
    simp only [size, ite_eq_right active, mul_zero, zero_mul, add_zero]
    linarith only [paid U P w k, held P k]
  rw [through_close]
  linarith only [paid U P w (k+1), held P (k+1)]

end Recall

end Rati.LogicalInduction.Compact
