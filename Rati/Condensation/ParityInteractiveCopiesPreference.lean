/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesWeights
import Rati.Condensation.ParityInteractiveCopiesRegret
import Rati.Condensation.ParityParallelPeak

/-!
# Strict comparisons under arbitrary positive row weights
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

namespace Prior

variable {q a b : ℝ} {m : Mode}
  (t : q ∈ Ioo (0 : ℝ) (1 / 2)) (x : 0 < a) (y : 0 < b)

include t x y

/-- The rule that marks the second state is a best response
precisely when that state is at most as likely as the first. -/
theorem preferred :
    q^2 * (1-q) * min a b ≤ q^2 * min a (b*(1-q)) ∧
      (q^2 * min a (b*(1-q)) ≤ q^2 * (1-q) * min a b ↔ b ≤ a) := by
  have e : 0 < 1-q := by linarith only [t.2]
  have p := sq_pos_of_pos t.1
  rw [mul_assoc, mul_le_mul_iff_right₀ p,mul_le_mul_iff_right₀ p]
  rcases le_or_gt b a with h|h
  · rw [min_eq_right h,min_eq_right ((mul_le_of_le_one_right y.le
      (sub_le_self 1 t.1.le)).trans h),mul_comm b]
    exact ⟨le_rfl,iff_of_true le_rfl h⟩
  rw [min_eq_left h.le]
  have r : (1-q)*a < min a (b*(1-q)) :=
    lt_min (mul_lt_of_lt_one_left x (sub_lt_self 1 t.1))
      ((mul_lt_mul_of_pos_left h e).trans_eq (mul_comm _ _))
  exact ⟨r.le,iff_of_false r.not_ge h.not_ge⟩

theorem early_challenge (u : q ≤ 2 / 9)
    (d : m = .stop ∨ m = .both ∨ m = .rare) :
    q^2 * min a (b*q) < priorCost q a b m .heavy := by
  have p := t.1
  have v : q < 1-2*q := by linarith only [u]
  have w := p.trans v
  have c := lt_min x y
  have e : q < 1 := t.2.trans (by norm_num)
  have z := sub_pos.mpr e
  have k := sub_le_self (1 : ℝ) p.le
  calc
    _ ≤ q^2 * min a b := mul_le_mul_of_nonneg_left
      (min_le_min le_rfl (mul_le_of_le_one_right y.le e.le)) (sq_nonneg _)
    _ < q * (1-2*q) * min a b := mul_lt_mul_of_pos_right
      (by rw [sq]; exact mul_lt_mul_of_pos_left v p) c
    _ ≤ _ := by
      rcases d with rfl|rfl|rfl
      · rw [price_challenge_stop t]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith only [p]) p.le) c.le
      · rw [price_challenge t]
        have l : (1-q)*min a b ≤ min (a*(1-q)) b :=
          le_min ((mul_le_mul_of_nonneg_left (min_le_left a b) z.le).trans_eq (mul_comm _ _))
            ((mul_le_of_le_one_left c.le k).trans (min_le_right _ _))
        refine le_trans ?_ (mul_le_mul_of_nonneg_left l (mul_pos p z).le)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg q]) p.le) c.le
      rw [price_challenge_rare t]
      exact mul_le_mul_of_nonneg_left (min_le_min ((le_div_iff₀ z).mpr
        (mul_le_of_le_one_right x.le k)) le_rfl) (mul_pos p w).le

omit t x y in
theorem small_rate {n : Noise} (h : switchNoise.p ≤ n.p) : rate n ≤ 2 / 9 := by
  rw [after h]
  exact Parallel.width_cap (threshold_lt.le.trans h)

end Prior

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
