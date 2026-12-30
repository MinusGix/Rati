/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMoving
import Rati.LogicalInduction.UniversalWeights

/-!
# Preserving an exploit after reweighting the orders

Suppose a market is pushed slightly toward a daily price vector that
respects every current portfolio bound. An exploit after the move still
exploits before the move if we reduce its stake in time. The reduction
must preserve unbounded peaks and make the cost of changes against
previous wealth summable. Both conditions involve only the history.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Adaptive Reader Finset Worldless

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {X Y Z : Market Φ ℚ} {T : Trader Φ ℚ} {f a d : ℕ → ℚ} {B : ℚ}

noncomputable def weighted (f : ℕ → ℚ) (T : Trader Φ ℚ) : Trader Φ ℚ :=
  fun n => f n • T n

/-- Summation by parts. Lower stakes never lose gains already banked
relative to the lower bound. -/
theorem weighted_reserve (mono : Antitone f) (le : f 0 ≤ 1) (nn : 0 ≤ B)
    (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit Y eval T w n)
    (n : ℕ) (w : World) (hw : w ∈ W.atDay n) :
    f n * (B + worldProfit Y eval T w n) ≤ B + worldProfit Y eval (weighted f T) w n := by
  have step (t) : dayProfit Y eval (weighted f T) w t = f t * dayProfit Y eval T w t :=
    portfolioProfit_smul ..
  induction n with
  | zero =>
    rw [worldProfit_zero, worldProfit_zero, step, mul_add]
    exact add_le_add_left (mul_le_of_le_one_left nn le) _
  | succ n ih =>
    have prev := W.anti (Nat.le_succ n) hw
    have nonneg : 0 ≤ B + worldProfit Y eval T w n :=
      by linarith only [risk n w prev]
    have safe := (mul_le_mul_of_nonneg_right (mono (Nat.le_succ n)) nonneg).trans (ih prev)
    rw [worldProfit_succ, worldProfit_succ, step, ← add_assoc, mul_add, ← add_assoc]
    exact add_le_add_left safe _

/-- The mark through the preceding date, before today's orders. -/
def previous (x : ℕ → World → ℚ) (n : ℕ) (w : World) : ℚ :=
  if n = 0 then 0 else x (n-1) w

noncomputable def marks (Y : Market Φ ℚ) (eval : World → Φ → ℚ)
    (T : Trader Φ ℚ) (n : ℕ) (w : World) : ℚ := worldProfit Y eval T w n

theorem marks_eq (Y : Market Φ ℚ) (eval : World → Φ → ℚ)
    (T : Trader Φ ℚ) (n : ℕ) (w : World) :
    marks Y eval T n w = previous (marks Y eval T) n w + dayProfit Y eval T w n := by
  cases n <;> simp [marks, previous, worldProfit_zero, worldProfit_succ]

theorem marks_bounded (bounded : ∀ j, ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b)
    (Y : Market Φ ℚ) (T : Trader Φ ℚ) (n : ℕ) :
    ∃ B, ∀ w ∈ W.atDay n, marks Y eval T n w ≤ B := by
  obtain ⟨b, bound⟩ := value_bounded bounded (holdings T n)
  refine ⟨b - outlay Y T n, fun w hw => ?_⟩
  rw [marks, profit]
  exact sub_le_sub_right ((le_abs_self _).trans (bound w (W.anti (Nat.zero_le _) hw))) _

private theorem fee {x y z a f d : ℚ} (nn : 0 ≤ B) (pos : 0 ≤ a) (half : a ≤ 1 / 2)
    (low : 0 ≤ d)
    (mix : y = a * z + (1 - a) * x)
    (floor : a * f * y - (B * a + d) ≤ a * f * z) :
    f * (x - y) ≤ 2 * (B * a + d) := by
  have le : (1 - a) * (f * (x - y)) ≤ B * a + d := by
    linarith only [floor, congrArg (fun v => f * v) mix]
  rcases le_total (f * (x - y)) 0 with neg | nonneg
  · exact neg.trans (by positivity)
  linarith only [le, mul_le_mul_of_nonneg_right half nonneg]

theorem day_fee
    (nn : 0 ≤ B) (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit Y eval T w n)
    (n : ℕ) (live : (W.atDay n).Nonempty)
    (pos : 0 ≤ a n) (half : a n ≤ 1 / 2) (small : 0 ≤ f n ∧ f n ≤ 1) (low : 0 ≤ d n)
    (mix : ∀ j, Y n j = a n * Z n j + (1 - a n) * X n j)
    (ref : Respects (W.atDay n) eval (Z n))
    (past : ∀ w ∈ W.atDay n, a n * f n * (1 + previous (marks Y eval T) n w) ≤ d n)
    (w : World) :
    dayProfit Y eval (weighted f T) w n - dayProfit X eval (weighted f T) w n ≤
      2 * (B * a n + d n) := by
  have pv : value (Y n) (T n) = a n * value (Z n) (T n) + (1 - a n) * value (X n) (T n) := by
    have eq : Y n = a n • Z n + (1 - a n) • X n := funext mix
    rw [eq, value_add_left, value_smul_left, value_smul_left]
  have floor : a n * f n * value (Y n) (T n) - (B * a n + d n) ≤
      value (Z n) ((a n * f n) • T n) := by
    apply ref _ _ _ live
    intro v hv
    have h : -B ≤ marks Y eval T n v := risk n v hv
    rw [marks_eq, dayProfit, profit_value] at h
    rw [value_smul]
    have fp := mul_nonneg pos small.1
    have le := mul_le_of_le_one_right pos small.2
    linarith only [past v hv, fp, mul_le_mul_of_nonneg_left h fp,
      mul_le_mul_of_nonneg_left le nn]
  rw [value_smul] at floor
  rw [dayProfit, dayProfit, weighted, portfolioProfit_smul, portfolioProfit_smul,
    ← mul_sub, profit_value, profit_value, sub_sub_sub_cancel_left]
  exact fee nn pos half low pv floor

/-- For a decreasing fraction in the unit interval, unbounded
reweighted peaks suffice to preserve exploitation. -/
theorem preserves (nn : 0 ≤ B)
    (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit Y eval T w n)
    (small : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (mono : Antitone f)
    (grow : ∀ M, ∃ n, ∃ w ∈ W.atDay n, M < f n * marks Y eval T n w) :
    ExploitsStream W eval Y (weighted f T) := by
  have line (n) (w) (hw : w ∈ W.atDay n) :
      f n * marks Y eval T n w ≤ B + worldProfit Y eval (weighted f T) w n :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left nn) (small n).1).trans
      (weighted_reserve mono (small 0).2 nn risk n w hw)
  refine ⟨⟨B, fun n w hw => ?_⟩, fun M => ?_⟩
  · have pos : 0 ≤ B + worldProfit Y eval T w n := by linarith only [risk n w hw]
    linarith only [weighted_reserve mono (small 0).2 nn risk n w hw,
        mul_nonneg (small n).1 pos]
  obtain ⟨n, w, hw, high⟩ := grow (B + M)
  exact ⟨n, w, hw, by linarith only [high, line n w hw]⟩

/-- A summable move toward any respecting price vector can be undone
using a decreasing schedule of stakes. It is enough that a reweighted
peak is unbounded and the previous wealth charge has a finite budget. -/
theorem weighted_exploits
    (exploit : ExploitsStream W eval Y T) (cost : FiniteCost a) (half : ∀ n, a n ≤ 1 / 2)
    (mix : ∀ n j, Y n j = a n * Z n j + (1 - a n) * X n j)
    (ref : ∀ n, Respects (W.atDay n) eval (Z n))
    (small : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (mono : Antitone f) (control : FiniteCost d)
    (past : ∀ n, ∀ w ∈ W.atDay n, a n * f n * (1 + previous (marks Y eval T) n w) ≤ d n)
    (grow : ∀ M, ∃ n, ∃ w ∈ W.atDay n, M < f n * marks Y eval T n w) :
    ExploitsStream W eval X (weighted f T) := by
  obtain ⟨b, loss⟩ := exploit.1
  have nn := abs_nonneg b
  have risk (n) (w) (hw : w ∈ W.atDay n) : -|b| ≤ worldProfit Y eval T w n :=
    (neg_le_neg (le_abs_self _)).trans (loss n w hw)
  have big := preserves nn risk small mono grow
  obtain ⟨L, cap⟩ := (((cost.scale nn).add control).scale (by norm_num : (0 : ℚ) ≤ 2)).2
  apply Reader.exploits_of_gap (M := L) big
  intro n w hw
  rw [worldProfit, worldProfit, ← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) (cap (n+1))
  intro t ht
  exact day_fee nn risk t ⟨w, W.anti (Nat.le_of_lt_succ (mem_range.mp ht)) hw⟩
    (cost.1 t) (half t) (small t) (control.1 t) (mix t) (ref t) (past t) w

end Rati.LogicalInduction.Universal.Effective.Moving
