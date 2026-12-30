/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGame

/-!
# Funding a new account strictly below the incoming price

Activate traders only after the chosen starting date. Lower-index
accounts hold cash, so even their combined value fits within half
the initial capital. Reserve three times the next allocation.
The difference between successive reserves is strictly larger
than the cost of entry.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}


open Barrier (weight pool account share book)

noncomputable section

/-- Leave the first m trader slots idle. Every trader is retained. -/
def delay (m : ℕ) (f : Family Φ) : Family Φ := fun k =>
  if k < m then fun _ _ => 0 else f (k - m)

theorem balance_zero (B : ℚ) (P : Market Φ ℚ) (n : ℕ) :
    Barrier.balance B P (fun _ => 0) n = (B, 0) := by
  simp [Barrier.balance, Universal.holdings]

theorem initial (m : ℕ) (P : Market Φ ℚ) :
    value (pool W eval (delay m f) P m) (P m) ≤ 1/2 := by
  rw [pool, value_sum]
  refine le_trans (sum_le_sum ?_) (Barrier.allocation m)
  intro i hi
  rcases (Nat.le_of_lt_succ (mem_range.mp hi)).eq_or_lt with rfl | early
  · exact Barrier.entry i
  have eq (n) : book (delay m f) P i n = (Barrier.deposit i, 0) := by
    simp only [book, delay, ite_eq_left ((Nat.unpair_left_le i).trans_lt early), balance_zero]
  unfold account
  split
  · rw [value_scale, share, eq, eq, value_cash, value_cash, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_left one_pos.le))
      (Barrier.positive i).le
  exact (Barrier.zero _).trans_le (Barrier.positive _).le

def save (n : ℕ) := 3 * weight (n+1)

theorem save_pos (n) : 0 < save n := mul_pos (by norm_num) (Barrier.positive _)

theorem save_start (m) : save m < 1/2 := by
  have le : (1/2 : ℚ)^m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold save weight
  rw [pow_succ, pow_succ]
  linarith

theorem spare (n) : weight (n+1) + save (n+1) < save n := by
  have two : 2 * weight (n+1+1) = weight (n+1) := by
    unfold weight
    rw [pow_succ _ (n+1+1)]
    ring
  unfold save
  linarith only [two, Barrier.positive (n+1)]

def carry (c : ℚ) (n : ℕ) (a : Gamble Φ ℚ) : Gamble Φ ℚ :=
  c • (a + (save n, 0))

theorem carry_value (c : ℚ) (n : ℕ) (a : Gamble Φ ℚ) (p : Φ → ℚ) :
    value (carry c n a) p = c * (value a p + save n) := by
  rw [carry, value_scale, value_add, value_cash]

theorem enough (cp : 0 < c) (n : ℕ) :
    Solvent W eval n (carry c n (pool W eval f P n)) := by
  intro w hw
  rw [carry_value]
  exact mul_nonneg cp.le (add_nonneg (Barrier.solvent_pool W eval f P n w hw) (save_pos n).le)

theorem first (cp : 0 < c) :
    value (carry c m (pool W eval (delay m f) P m)) (P m) <
      value (c, 0) (P m) := by
  rw [carry_value, value_cash]
  exact (mul_lt_mul_of_pos_left (show value (pool W eval (delay m f) P m) (P m) + save m < 1 by
    linarith only [initial (W := W) (eval := eval) (f := f) m P, save_start m]) cp).trans_eq
      (mul_one _)

theorem next (cp : 0 < c)
    (fair : ∀ b, Solvent W eval (n + 1) b → 0 ≤ value b (P (n + 1))) :
    value (carry c (n + 1) (pool W eval f P (n + 1))) (P (n + 1)) <
      value (carry c n (pool W eval f P n)) (P (n + 1)) := by
  rw [carry_value, carry_value]
  apply mul_lt_mul_of_pos_left _ cp
  linarith only [Barrier.pool_step_of_fair (f := f) fair, spare n]

end

end Game

end Rati.LogicalInduction.Compact
