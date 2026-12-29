/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastHierarchy
import Rati.LogicalInduction.ForecastCalendar

/-!
# An efficient separation between live and settled likelihood ratios

On the all-true path the price of false is 4⁻⁽ⁿ⁺¹⁾. Every predictor has
bounded settled capital. A polynomial-time desk nevertheless exploits
by selling 2ⁿ shares. The gain is visible only while false is possible.
-/

namespace LogicalClockExamples

open Rati.LogicalInduction Forecast BitCost

def truth : Forecast.Path := fun _ => true

def a (n : ℕ) : ℚ := (1/2)^n

def p : Rule := fun w => 1 - a w.length ^ 2 / 4

def q : Rule := fun w => -(2^w.length)

theorem ap (n : ℕ) : 0 < a n ∧ a n ≤ 1 :=
  ⟨by unfold a; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem good : Interior p := by
  intro w
  have ha := ap w.length
  unfold p
  constructor <;> nlinarith

theorem fast_p : Fast p := by
  have f : Fast (fun w : Word => a w.length) := fast_power _
  unfold p
  simpa only [pow_two] using (Fast.const 1).sub ((f.mul f).div (Fast.const 4))

theorem fast_q : Fast q := (fast_power 2).neg

theorem no_settled_win : Unpredictable p truth := by
  intro f _ hf h
  let d := capital p f
  have game : Martingale p d := capital_game good hf
  have bound (n : ℕ) : (1+a n) * d (past truth n) ≤ 2 := by
    induction n with
    | zero => simp [d, a]; norm_num
    | succ n ih =>
      have fair := game.fair (past truth n)
      have neg := mul_nonneg (sub_nonneg.mpr (good (past truth n)).2.le)
        (game.nonneg (past truth n ++ [false]))
      have h0 : p (past truth n) * d (past truth n ++ [true]) ≤ d (past truth n) := by
        linarith
      have h1 : 1 + a (n+1) ≤ (1+a n) * p (past truth n) := by
        have l := ap n
        have t : a n ^ 2 ≤ a n := by nlinarith
        rw [p, past_length, show a (n+1) = a n / 2 by simp [a, pow_succ, div_eq_mul_inv]]
        nlinarith [mul_le_mul_of_nonneg_right t (by linarith : 0 ≤ 1+a n)]
      rw [past_succ]
      exact (mul_le_mul_of_nonneg_right h1 (game.nonneg _)).trans (by
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_left h0 (by linarith [(ap n).1])).trans ih)
  obtain ⟨n, hn⟩ := h 2
  have le := mul_nonneg (ap n).1.le (game.nonneg (past truth n))
  change 2 < d (past truth n) at hn
  linarith [bound n]

theorem settled (n : ℕ) : balance p q (past truth n) = (a n - 1)/2 := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [past_succ, balance_snoc, ih, q, p, past_length, edge]
    have ha : (2:ℚ)^n * a n = 1 := by rw [a, ← mul_pow]; norm_num
    have h := congrArg (fun z => z * a n) ha
    simp only [truth, bit, ↓reduceIte] at *
    rw [show a (n+1) = a n / 2 by simp [a, pow_succ, div_eq_mul_inv]]
    linarith

theorem live_win {P : Market ℕ ℚ} (hp : Quotes truth P p) :
    ExploitsStream (live truth) payoff P (wager truth q) := by
  have marks (n : ℕ) (b : Bool) :
      balance p q (past truth n ++ [b]) = (a (n+1) - 1)/2 + if b then 0 else 2^n := by
    have h := settled (n+1)
    rw [past_succ, balance_snoc] at h
    rw [balance_snoc, ← h]
    simp only [q, past_length, edge, truth, bit]
    cases b <;> simp
    ring
  constructor
  · refine ⟨1, fun n w hw => ?_⟩
    rw [wager_mark hp _ hw, marks]
    split <;> linarith [(ap (n+1)).1, show 0 < (2:ℚ)^n by positivity]
  · intro M
    obtain ⟨n, hn⟩ := exists_nat_gt (M+1)
    obtain ⟨w, hw, e⟩ := possible truth n false
    refine ⟨n, w, hw, ?_⟩
    rw [wager_mark hp _ hw, e, marks]
    have hk : (n:ℚ) < 2^n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
    norm_num
    linarith [(ap (n+1)).1]

example {P : Market ℕ ℚ} (hp : Quotes truth P p) :
    Unpredictable p truth ∧
    ¬ IsLogicalInductorStream (live truth) payoff (wagers truth) P :=
  ⟨no_settled_win, fun h => h _ ⟨q, fast_q, rfl⟩ (live_win hp)⟩

end LogicalClockExamples
