/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastSeparation

/-!
# A single fast learner for any common polynomial evaluator

The same triangular pool that supports diagonal avoidance gives an
online learning theorem in the other direction. Keep a geometric reserve
for future entrants and forecast proportionally to the two child values.
This competes with every admitted expert on every finite string.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

/-- A positive value with enough capital set aside for all later admissions. -/
def bank (d : ArrayRule) (w : Word) : ℚ := total d w + 2 / 2^w.length

def learn (d : ArrayRule) (w : Word) : ℚ :=
  bank d (w ++ [true]) / (bank d (w ++ [true]) + bank d (w ++ [false]))

variable {d : ArrayRule}

theorem fast_bank (h : Uniform (fun z : ℕ × ℕ => d z.1 z.2)) : Fast (bank d) :=
  (fast_total h).add ((Fast.const 2).div (fast_power 2))

theorem fast_learn (h : Uniform (fun z : ℕ × ℕ => d z.1 z.2)) : Fast (learn d) :=
  let a := (fast_bank h).comp (Fast.id.append (Fast.const [true]))
  let b := (fast_bank h).comp (Fast.id.append (Fast.const [false]))
  a.div (a.add b)

namespace Valid

theorem bank_min (h : Valid d) (w : Word) : 2 / 2^w.length ≤ bank d w :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun k _ => h.cohort_nonneg w k)

theorem bank_pos (h : Valid d) (w : Word) : 0 < bank d w :=
  lt_of_lt_of_le (by positivity) (h.bank_min w)

theorem proper_learn (h : Valid d) : Proper (learn d) := by
  intro w
  have a := h.bank_pos (w ++ [true])
  have b := h.bank_pos (w ++ [false])
  exact ⟨div_nonneg a.le (add_pos a b).le, (div_le_one (add_pos a b)).mpr
    (le_add_of_nonneg_right b.le)⟩

theorem bank_step (h : Valid d) (w : Word) :
    bank d (w ++ [true]) + bank d (w ++ [false]) ≤ 2 * bank d w := by
  have e : total d (w ++ [true]) + total d (w ++ [false]) =
      2 * (total d w + cohort d w.length w) := by
    simp only [total, List.length_append, List.length_singleton, h.pool_fair]
    rw [pool, Finset.sum_range_succ, pool]
  simp only [bank, List.length_append, List.length_singleton, pow_succ]
  rw [show (2:ℚ)/(2^w.length*2) = 1 / 2^w.length by field_simp]
  linarith [h.admission w, show (2:ℚ) / 2^w.length = 2 * (1 / 2^w.length) by ring]

theorem fraction (h : Valid d) (w : Word) (b : Bool) :
    mass (learn d w) b =
      bank d (w ++ [b]) / (bank d (w ++ [true]) + bank d (w ++ [false])) := by
  have a := h.bank_pos (w ++ [true])
  have c := h.bank_pos (w ++ [false])
  cases b
  · simp only [mass, learn, Bool.false_eq_true, ite_false]
    field_simp
    ring
  · rfl

/-- Forecasting by child values reinvests any slack. -/
theorem wealth (h : Valid d) (w : Word) : bank d w ≤ 2 * capital coin (learn d) w := by
  induction w using List.reverseRecOn with
  | nil => norm_num [bank, total, pool]
  | append_singleton w b ih =>
    have a := h.bank_pos (w ++ [true])
    have c := h.bank_pos (w ++ [false])
    have e := h.bank_pos (w ++ [b])
    have eq : mass (coin w) b = 1 / 2 := by cases b <;> norm_num [coin, mass]
    rw [capital_snoc, h.fraction, eq]
    field_simp
    have upper := (h.bank_step w).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
    linarith only [upper]

theorem member (h : Valid d) {k i : ℕ} (hi : i ≤ k) (w : Word) :
    d k i w ≤ bank d w * 8^k := by
  rcases le_or_gt w.length k with early|late
  · apply ((h.fair k i).max_capital (h.initial k i) w).trans
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.bank_min w) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_pow]
    have a : ((2:ℚ) * 2)^w.length ≤ 8^k :=
      (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2*2) early).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
    linarith [show (0:ℚ) ≤ 8^k by positivity]
  have a : d k i w / 8^k ≤ cohort d k w := Finset.single_le_sum
    (f := fun j => d k j w / 8^k)
    (fun j _ => div_nonneg ((h.fair k j).nonneg w) (by positivity))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have b : cohort d k w ≤ total d w :=
    Finset.single_le_sum (f := fun j => cohort d j w) (fun j _ => h.cohort_nonneg w j)
      (Finset.mem_range.mpr late)
  exact (div_le_iff₀ (by positivity : (0:ℚ) < 8^k)).mp
    ((a.trans b).trans (le_add_of_nonneg_right (by positivity)))

theorem compete (h : Valid d) {k i : ℕ} (hi : i ≤ k) (w : Word) :
    d k i w ≤ (2 * 8^k) * capital coin (learn d) w := by
  apply (h.member hi w).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (h.wealth w) (by positivity)

theorem transfer (h : Valid d) {k i : ℕ} (hi : i ≤ k) {x : Path} (win : Wins (d k i) x) :
    Wins (capital coin (learn d)) x := by
  intro M
  obtain ⟨n, hn⟩ := win ((2 * 8^k) * M)
  exact ⟨n, lt_of_mul_lt_mul_left (hn.trans_le (h.compete hi _)) (by positivity)⟩

end Valid

end Rati.LogicalInduction.Forecast
