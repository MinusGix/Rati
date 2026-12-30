/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonalTicket

/-!
# One side of the market

A column contains a budgeted account for each horizon. At date n
only horizons through n have begun. Positive positions, the cost of
carrying shorts and errors due to resetting all have separate bounds.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset
open Horizon (scale scale_pos scale_le)

variable {i n : ℕ} {a b d : ℚ}

abbrev Column := ℕ → Ticket

def debit (x : Column) (n : ℕ) := ∑ i ∈ range (n + 1), weight i * (x i).debit

def reaction (x : Column) (n : ℕ) (d : ℚ) :=
  ∑ i ∈ range (n + 1), (x i).reaction i d

def bill (x : Column) (n : ℕ) (d : ℚ) :=
  ∑ i ∈ range (n + 1), (x i).bill i d

def bank (x : Column) (n : ℕ) := ∑ i ∈ range (n + 1), prior i * (x i).before.mean

def due (x : Column) (n : ℕ) (d : ℚ) := ∑ i ∈ range (n + 1), (x i).due i d

structure Valid (x : Column) (n : ℕ) (a b : ℚ) : Prop where
  books : ∀ i ≤ n, (x i).Valid i a b
  cap : debit x n ≤ 4096

theorem due_nn (x : Column) (n : ℕ) (d : ℚ) : 0 ≤ due x n d :=
  sum_nonneg fun i _ => Ticket.due_nn i _ _

variable {x y : Column}

namespace Valid

variable (ok : Valid x n a b)

include ok

theorem bank_low : -3 ≤ bank x n := by
  have paid : ∑ i ∈ range (n + 1), -(3 * weight i) ≤ bank x n := by
    refine sum_le_sum fun i hi => ?_
    have funded := (ok.books i (Nat.le_of_lt_succ (mem_range.mp hi))).funded
    have low : -3 ≤ (x i).before.mean := by
      unfold Balance.mean
      linarith only [funded.1, funded.2]
    have le : prior i ≤ weight i := mul_le_of_le_one_right (weight_pos i).le (scale_le i)
    linarith only [le, mul_le_mul_of_nonneg_left low (prior_pos i).le]
  rw [sum_neg_distrib, ← mul_sum] at paid
  linarith only [paid, total_weight (n+1)]

omit ok in
theorem outer (edge : a + b = 1 / 4) : reaction x n (a + b) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have zero := fade_zero (i := i) (d := a + b) (by linarith only [scale_le i, edge])
  simp [Ticket.reaction, zero]

variable (ha : Box a) (hb : Box b)
/-- Sum a uniform allowance and a linear multiple of the carried debit. -/
theorem allowance {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∑ i ∈ range (n + 1), weight i * (p + q * (x i).debit) ≤ p + q * 4096 := by
  have eq : ∑ i ∈ range (n + 1), weight i * (p + q * (x i).debit) =
      p * (∑ i ∈ range (n + 1), weight i) + q * debit x n := by
    rw [debit, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [eq]
  exact add_le_add (mul_le_of_le_one_right hp (total_weight _))
    (mul_le_mul_of_nonneg_left ok.cap hq)

include ha hb

theorem high : reaction x n (a + b) ≤ 272 := by
  have small := sum_le_sum (s := range (n + 1)) fun i hi =>
    (ok.books i (Nat.le_of_lt_succ (mem_range.mp hi))).high ha hb
  unfold reaction
  refine small.trans ?_
  convert ok.allowance (by norm_num : (0 : ℚ) ≤ 16) (by norm_num : (0 : ℚ) ≤ 1/16) using 1
  · apply sum_congr rfl
    intros
    ring
  norm_num

theorem gain :
    8 * bill x n (a + b) ≤ (a + b) * (reaction x n (a + b) + 4376) := by
  have paid := sum_le_sum (s := range (n + 1)) fun i hi =>
    (ok.books i (Nat.le_of_lt_succ (mem_range.mp hi))).gain ha hb
  rw [← mul_sum, ← mul_sum, sum_add_distrib] at paid
  refine paid.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (add_nonneg ha.1 hb.1))
  convert ok.allowance (by norm_num : (0 : ℚ) ≤ 24) (by norm_num : (0 : ℚ) ≤ 17/16) using 1
  norm_num

end Valid

/-- Consecutive rows. A reset erases the old position. Otherwise the new
debit is bounded by one eighth of the shortfall from eight. -/
structure Follows (x y : Column) (n : ℕ) (d : ℚ) : Prop where
  book : ∀ i ≤ n, (y i).before.mean = (x i).next i d
  fresh : (y (n + 1)).before.mean = 0
  empty : (y (n + 1)).debit = 0
  reset : ∀ i ≤ n, (x i).Reset i d → (y i).debit = 0
  rolls : ∀ i ≤ n, ¬ (x i).Reset i d → 8 * (y i).debit ≤ 8 - (x i).close

namespace Follows

variable (f : Follows x y n (a + b)) (ok : Valid x n a b) (ha : Box a) (hb : Box b)

include f ok ha hb

theorem cost : bank y (n + 1) - bank x n + due x n (a + b) ≤ bill x n (a + b) + 64 * (a + b) := by
  have paid := sum_le_sum (s := range (n + 1)) fun i hi =>
    (x i).expense (ok.books i (Nat.le_of_lt_succ (mem_range.mp hi))) ha hb
  simp only [mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum] at paid
  have eq : bank y (n + 1) = ∑ i ∈ range (n + 1), prior i * (x i).next i (a + b) := by
    rw [bank, sum_range_succ, f.fresh, mul_zero, add_zero]
    exact sum_congr rfl fun i hi => by rw [f.book i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq]
  refine paid.trans (add_le_add_right ?_ _)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (total_weight _))
    (add_nonneg ha.1 hb.1)

theorem carry (cleared : -30000 ≤ reaction x n (a + b)) : debit y (n + 1) ≤ 4096 := by
  have each (i : ℕ) (hi : i ∈ range (n + 1)) :
      8 * (weight i * (y i).debit) ≤
        weight i * (16 + 1 / 16 * (x i).debit) - (x i).reaction i (a + b) := by
    have le := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases hit : (x i).Reset i (a + b)
    · rw [f.reset i le hit, mul_zero, mul_zero]
      linarith only [(ok.books i le).high ha hb]
    have small := le_of_not_gt (not_or.mp hit).1
    rw [Ticket.reaction, fade_one small, mul_one]
    linarith only [mul_le_mul_of_nonneg_left (f.rolls i le hit) (weight_pos i).le,
      weight_pos i, mul_nonneg (weight_pos i).le (x i).debit_nn]
  have paid := sum_le_sum each
  rw [← mul_sum, sum_sub_distrib] at paid
  have cap := ok.allowance (by norm_num : (0 : ℚ) ≤ 16) (by norm_num : (0 : ℚ) ≤ 1/16)
  rw [debit, sum_range_succ, f.empty, mul_zero, add_zero]
  unfold reaction at cleared
  linarith only [paid, cap, cleared]

end Follows

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
