/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DecisionWord
import Rati.Condensation.ParityCorrelation

/-!
# A logarithmic overhead independent of noise and forecast accuracy
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist

def fee (n : ℕ) := wordOverhead n 4 2

theorem fee_eq (n : ℕ) :
    fee n = 2 * log (n+1 : ℝ) + (1 + log (log (1+4^n : ℝ))) + log 3 := by
  simp only [fee,wordOverhead,decisionOverhead,Cover.overhead,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,log_pow]
  norm_num

theorem four : log 4 = 2 * log 2 := by
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
  norm_num

theorem fee_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ fee n := by
  have h : (4 : ℝ) ≤ 4^n := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn)
  have h₁ : 1 ≤ log (1+4^n : ℝ) := by
    refine le_trans (b:=log 4) ?_ (log_le_log (by norm_num) (by linarith only [h]))
    rw [four]
    linarith only [Weak.ln_two.1]
  rw [fee_eq]
  have a : 0 ≤ log (n+1 : ℝ) := log_nonneg (by simp)
  have b : 0 ≤ log (3:ℝ) := log_nonneg (by norm_num)
  linarith only [a,b,log_nonneg h₁]

theorem fee_bound (n : ℕ) :
    1 + fee n + log (n+1:ℝ) ≤ 3.43 + 4 * log (n+1:ℝ) := by
  have h : (1:ℝ) + 4^n ≤ 4^(n+1) := by
    rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=n)]
  have a := log_le_log (log_pos (by simp)) (log_le_log (by positivity) h)
  have b := log_pos (by norm_num : (1:ℝ) < 4)
  rw [log_pow,Nat.cast_add,Nat.cast_one,log_mul (by positivity) b.ne'] at a
  have k := log_le_sub_one_of_pos (show 0 < 3 * log 4 / 4 by positivity)
  rw [log_div (by positivity) (by norm_num),log_mul (by norm_num) b.ne'] at k
  rw [fee_eq]
  linarith only [a,k,four,Weak.ln_two.2]

theorem thousand_fee : 3.43 + 4 * log (1001:ℝ) < 31.1 := by
  have h := log_le_sub_one_of_pos (show 0 < (1001:ℝ) / 2^10 by norm_num)
  rw [log_div (by norm_num) (by norm_num),log_pow] at h
  norm_num at h
  linarith only [h,Weak.ln_two.2]

end Rati.Condensation.NoisyParity.Words.Fitted
