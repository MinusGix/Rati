/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBarrier

/-!
# Trading accounts with delayed entry

Assign each trader one account per possible integer loss bound.
The account enters at its own index. Reduce its scale to fit the
allocated capital, taking past profits into account. Retire it
permanently if the proposed loss bound is violated.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Barrier

open BooleanFrontier
open Universal (Centered)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}


noncomputable section

/-- Shares and cash held by a trader, including a deposit of B. -/
def balance (B : ℚ) (P : Market Φ ℚ) (T : Trader Φ ℚ) (n : ℕ) : Gamble Φ ℚ :=
  (B - ∑ i ∈ range (n + 1), Universal.value (P i) (T i), Universal.holdings T n)

theorem amount (B : ℚ) (P : Market Φ ℚ) (T : Trader Φ ℚ) (n : ℕ)
    (eval : World → Φ → ℚ) (w : World) :
    value (balance B P T n) (eval w) = B + worldProfit P eval T w n := by
  change B - _ + Universal.value (eval w) (Universal.holdings T n) = _
  rw [Universal.holdings, Universal.value_finset_sum]
  simp only [worldProfit, dayProfit, Universal.profit_value, sum_sub_distrib]
  ring

theorem unchanged (B : ℚ) (P : Market Φ ℚ) (T : Trader Φ ℚ) (n : ℕ) :
    value (balance B P T (n + 1)) (P (n + 1)) = value (balance B P T n) (P (n + 1)) := by
  rw [amount _ _ _ _ P, amount _ _ _ _ P, worldProfit_succ, dayProfit, Universal.profit_value,
    sub_self, add_zero]

def weight (i : ℕ) : ℚ := (1/2)^(i+1) / 2

theorem positive (i) : 0 < weight i := by unfold weight; positivity

theorem allocation (n : ℕ) : ∑ i ∈ range (n + 1), weight i ≤ 1/2 := by
  unfold weight
  rw [← sum_div, Rati.Math.sum_half_pow_succ]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by norm_num)

def deposit (i : ℕ) := (i.unpair.2 : ℚ) + 1

def book (f : Family Φ) (P : Market Φ ℚ) (i n : ℕ) : Gamble Φ ℚ :=
  balance (deposit i) P (f i.unpair.1 P) n

def share (f : Family Φ) (P : Market Φ ℚ) (i : ℕ) :=
  weight i / (1 + |value (book f P i i) (P i)|)

theorem share_pos (f : Family Φ) (P : Market Φ ℚ) (i) : 0 < share f P i :=
  div_pos (positive i) (by positivity)

def Active (W : WorldStream World) (eval : World → Φ → ℚ) (f : Family Φ)
    (P : Market Φ ℚ) (i n : ℕ) := ∀ j ≤ n, Solvent W eval j (book f P i j)

open scoped Classical in
def account (W : WorldStream World) (eval : World → Φ → ℚ) (f : Family Φ)
    (P : Market Φ ℚ) (i n : ℕ) : Gamble Φ ℚ :=
  if Active W eval f P i n then share f P i • book f P i n else 0

def pool (W : WorldStream World) (eval : World → Φ → ℚ) (f : Family Φ)
    (P : Market Φ ℚ) (n : ℕ) : Gamble Φ ℚ :=
  ∑ i ∈ range (n + 1), account W eval f P i n

@[simp] theorem zero (p : Φ → ℚ) : value (0 : Gamble Φ ℚ) p = 0 :=
  value_cash 0 p

theorem solvent (W : WorldStream World) (eval : World → Φ → ℚ) (f : Family Φ)
    (P : Market Φ ℚ) (i n : ℕ) : Solvent W eval n (account W eval f P i n) := by
  intro w hw
  unfold account
  split
  · next on =>
      rw [value_scale]
      exact mul_nonneg (share_pos ..).le (on n le_rfl w hw)
  exact (zero _).ge

theorem solvent_pool (W : WorldStream World) (eval : World → Φ → ℚ)
    (f : Family Φ) (P : Market Φ ℚ) (n) : Solvent W eval n (pool W eval f P n) := by
  intro w hw
  rw [pool, value_sum]
  exact sum_nonneg fun i _ => solvent W eval f P i n w hw

theorem entry (i : ℕ) : value (account W eval f P i i) (P i) ≤ weight i := by
  unfold account
  split
  · rw [value_scale, share, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_left one_pos.le))
      (positive i).le
  exact (zero _).trans_le (positive i).le

theorem rollover
    (fair : ∀ b, Solvent W eval (n + 1) b → 0 ≤ value b (P (n + 1))) (i : ℕ) :
    value (account W eval f P i (n + 1)) (P (n + 1)) ≤
      value (account W eval f P i n) (P (n + 1)) := by
  by_cases on : Active W eval f P i (n + 1)
  · have old : Active W eval f P i n := fun j hj => on j (hj.trans (Nat.le_succ _))
    simp only [account, ite_eq_left on, ite_eq_left old, value_scale, book, unchanged, le_refl]
  rw [account, ite_eq_right on, zero]
  exact fair _ ((solvent W eval f P i n).later (Nat.le_succ n))

theorem pool_step_of_fair
    (fair : ∀ b, Solvent W eval (n + 1) b → 0 ≤ value b (P (n + 1))) :
    value (pool W eval f P (n + 1)) (P (n + 1)) ≤ value (pool W eval f P n) (P (n + 1)) +
      weight (n + 1) := by
  rw [pool, value_sum, sum_range_succ, pool, value_sum]
  exact add_le_add (sum_le_sum fun i _ => rollover fair i) (entry _)

theorem pool_step (h : Interior W eval D K) (hit : P (n + 1) ∈ D (n + 1)) :
    value (pool W eval f P (n + 1)) (P (n + 1)) ≤ value (pool W eval f P n) (P (n + 1)) +
      weight (n + 1) := by
  exact pool_step_of_fair fun _ safe => h.quote hit safe

end

end Barrier

end Rati.LogicalInduction.Compact
