/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Stirling
import Rati.LogicalInduction.ForecastBernoulli

/-!
# Uniform error for Bernoulli evidence including boundary cells

Two elementary forms of Stirling's estimates suffice. Each factorial
contributes a half logarithm. The two factorials in the half-integer
product cancel this term. The constants hold at zero counts too.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Coding

open Rati.LogicalInduction Forecast Forecast.Routing BitCost Real Finset

open Stirling

def mainTerm (n : ℕ) : ℝ := n * log n - n

def penalty (n : ℕ) : ℝ := log (n + 1) / 2

def remainder (n : ℕ) : ℝ := log (n.factorial : ℝ) - mainTerm n - log n / 2

theorem two_bounds : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  have h := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at h
  constructor
  · linarith
  · linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem exact_remainder {n : ℕ} (h : 0 < n) :
    remainder n = log (stirlingSeq n) + log 2 / 2 := by
  rw [log_stirlingSeq_formula, log_mul (by norm_num) (by positivity),
    log_div (by positivity) (by positivity), log_exp]
  unfold remainder mainTerm
  ring

theorem remainder_bounds {n : ℕ} (h : 0 < n) : 11/12 ≤ remainder n ∧ remainder n ≤ 1 := by
  rw [exact_remainder h]
  cases n with
  | zero => omega
  | succ n =>
    have lower := log_stirlingSeq_bounded_by_constant n
    have upper : log (stirlingSeq (n+1)) ≤ log (stirlingSeq 1) :=
      log_stirlingSeq'_antitone (Nat.zero_le n)
    rw [stirlingSeq_one, log_div (by positivity) (by positivity), log_exp,
      log_sqrt (by norm_num)] at upper
    constructor <;> linarith

theorem remainder_anti {n : ℕ} (h : 0 < n) : remainder (2*n) ≤ remainder n := by
  rw [exact_remainder h, exact_remainder (by omega : 0 < 2*n)]
  refine add_le_add ?_ le_rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [show 2 * m.succ = (2*m+1).succ by omega]
  exact log_stirlingSeq'_antitone (show m ≤ 2*m+1 by omega)

theorem factorial_error (n : ℕ) :
    0 ≤ log (n.factorial : ℝ) - mainTerm n - penalty n ∧
      log (n.factorial : ℝ) - mainTerm n - penalty n ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp [mainTerm, penalty]
  have lo := log_le_log (show (0:ℝ) < n by positivity)
    (show (n:ℝ) ≤ n+1 by linarith)
  have one : (1:ℝ) ≤ n := by exact_mod_cast h
  have hi := log_le_log (show (0:ℝ) < n+1 by positivity)
    (show (n:ℝ)+1 ≤ 2*n by linarith)
  rw [log_mul (by norm_num) (by positivity)] at hi
  obtain ⟨a,b⟩ := remainder_bounds h
  unfold remainder at a b
  unfold penalty
  constructor <;> linarith [two_bounds.2]

theorem halves_error (n : ℕ) :
    0 ≤ log (halves n : ℝ) - mainTerm n ∧
      log (halves n : ℝ) - mainTerm n ≤ 1/2 := by
  rcases n.eq_zero_or_pos with rfl | h
  · norm_num [mainTerm]
  have eq : log (halves n : ℝ) - mainTerm n =
      remainder (2*n) - remainder n + log 2 / 2 := by
    unfold halves remainder mainTerm
    push_cast
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, show log 4 = log 2 + log 2 by
        rw [← log_mul (by norm_num) (by norm_num)]
        norm_num, log_mul (by norm_num) (by positivity)]
    ring
  rw [eq]
  have a := (remainder_bounds (show 0 < 2*n by omega)).1
  have b := (remainder_bounds h).2
  constructor <;> linarith [two_bounds.1, two_bounds.2, remainder_anti h]

end Rati.SLT.Disclosure.Coding
