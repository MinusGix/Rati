/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionStirling

/-!
# The best constant forecast on each record

Fit is log likelihood relative to the fair coin, maximized over a
single Bernoulli parameter in hindsight. We include both endpoints
and the empty record. A parameter assigning zero to an observed
symbol is excluded so a totalized logarithm cannot reward bankruptcy.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Coding

open Rati.LogicalInduction Forecast Forecast.Routing BitCost Real Finset

def fit (w : Word) : ℝ :=
  w.length * log 2 + mainTerm (w.count true) + mainTerm (w.count false) - mainTerm w.length

def score (w : Word) (p q : ℝ) : ℝ :=
  w.length * log 2 + w.count true * log p + w.count false * log q

structure Supports (w : Word) (p q : ℝ) : Prop where
  nonneg_left : 0 ≤ p
  nonneg_right : 0 ≤ q
  total : p + q = 1
  left : 0 < w.count true → 0 < p
  right : 0 < w.count false → 0 < q

theorem cell_bound {a n : ℕ} {p : ℝ} (hp : 0 ≤ p) (ha : 0 < a → 0 < p)
    (le : a ≤ n) :
    (a:ℝ) * log p ≤ mainTerm a - a * log n + n * p := by
  rcases a.eq_zero_or_pos with rfl | h
  · simp only [mainTerm, Nat.cast_zero, zero_mul, sub_zero]
    positivity
  have hn := h.trans_le le
  have pos := ha h
  have bound := log_le_sub_one_of_pos (show (0:ℝ) < n * p / a by positivity)
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) pos.ne'] at bound
  have e : (a:ℝ) * (n * p / a) = n * p := by field_simp
  unfold mainTerm
  linarith [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg a), e]

theorem num_eq (w : Word) :
    (w.count true : ℝ) + w.count false = w.length := by exact_mod_cast counts w

theorem score_le_fit {w : Word} {p q : ℝ} (h : Supports w p q) : score w p q ≤ fit w := by
  have a := cell_bound h.nonneg_left h.left (List.count_le_length (l := w))
  have b := cell_bound h.nonneg_right h.right (List.count_le_length (l := w))
  have e := congrArg (fun z : ℝ => z * log w.length) (num_eq w)
  have f := congrArg (fun z : ℝ => (w.length:ℝ) * z) h.total
  unfold score fit
  unfold mainTerm at *
  linarith

theorem cell_eq {a n : ℕ} (hn : 0 < n) :
    (a:ℝ) * log ((a:ℝ) / n) = mainTerm a + a - a * log n := by
  rcases a.eq_zero_or_pos with rfl | h
  · simp [mainTerm]
  rw [log_div (by positivity) (by positivity), mainTerm]
  ring

theorem attained (w : Word) : ∃ p q, Supports w p q ∧ score w p q = fit w := by
  rcases w.length.eq_zero_or_pos with h | h
  · have e := List.length_eq_zero_iff.mp h
    subst w
    refine ⟨1/2, 1/2, ?_, by simp [score, fit, mainTerm]⟩
    constructor <;> norm_num
  refine ⟨(w.count true:ℝ)/w.length, (w.count false:ℝ)/w.length, ?_, ?_⟩
  · exact ⟨by positivity, by positivity,
      by rw [← add_div, num_eq, div_self (by positivity)],
      fun _ => by positivity, fun _ => by positivity⟩
  · have e := congrArg (fun z : ℝ => z * log w.length) (num_eq w)
    rw [score, cell_eq h, cell_eq h, fit]
    unfold mainTerm
    linarith [num_eq w]

theorem fit_nonneg (w : Word) : 0 ≤ fit w := by
  have hs : Supports w (1/2) (1/2) := by constructor <;> norm_num
  have h := score_le_fit hs
  have e := congrArg (fun z : ℝ => z * log 2) (num_eq w)
  rw [score, one_div, log_inv] at h
  linarith

theorem kt_log (w : Word) :
    log (capital coin kt w : ℝ) = w.length * log 2 + log (halves (w.count true) : ℝ)
      + log (halves (w.count false) : ℝ) - log (w.length.factorial : ℝ) := by
  have a : (0:ℝ) < halves (w.count true) := by exact_mod_cast halves_pos _
  have b : (0:ℝ) < halves (w.count false) := by exact_mod_cast halves_pos _
  rw [capital_kt]
  push_cast
  rw [log_div (by positivity) (by positivity), log_mul (by positivity) b.ne',
    log_mul (by positivity) a.ne', log_pow]

/-- One nat of error uniformly over all records. -/
theorem kt_error (w : Word) :
    |log (capital coin kt w : ℝ) - (fit w - penalty w.length)| ≤ 1 := by
  obtain ⟨a,b⟩ := halves_error (w.count true)
  obtain ⟨c,d⟩ := halves_error (w.count false)
  obtain ⟨e,f⟩ := factorial_error w.length
  rw [kt_log, fit, abs_le]
  constructor <;> linarith

end Rati.SLT.Disclosure.Coding
