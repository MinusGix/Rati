/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CoordinateTests

/-!
# One counting bound for local tests, conditional corrections and lists

A row of Pascal's triangle, weighted by powers of C and summed through r.
Evaluating the binomial at a smaller argument bounds the logarithm
uniformly in r, even when the number of positions grows with n.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

def count (C : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, r + 1 => count C n (r + 1) + C * count C n r

variable {n r : ℕ} {C z : ℝ}

@[simp] theorem count_zero (C : ℝ) (n : ℕ) : count C n 0 = 1 := by
  cases n <;> rfl

theorem count_one (c : 0 ≤ C) (n r : ℕ) : 1 ≤ count C n r := by
  induction n generalizing r with
  | zero => exact le_rfl
  | succ n ih =>
    cases r with
    | zero => exact le_rfl
    | succ r =>
      exact (ih _).trans (le_add_of_nonneg_right (mul_nonneg c (zero_le_one.trans (ih _))))

theorem choose_count (c : 0 ≤ C) :
    (n.choose r : ℝ) * C ^ r ≤ count C n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [count]
    | succ r => simp [count]
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [Nat.choose, Nat.cast_add, add_mul, add_comm, count]
      refine add_le_add (@ih (r + 1)) ?_
      exact le_trans (le_of_eq (by rw [pow_succ]; ring)) (mul_le_mul_of_nonneg_left (@ih r) c)

theorem count_bound (c : 0 ≤ C) (p : z ∈ Ioc (0 : ℝ) 1) :
    count C n r * z ^ r ≤ (1 + C * z) ^ n := by
  have a := p.1
  have b : 1 ≤ 1 + C * z := le_add_of_nonneg_right (mul_nonneg c a.le)
  induction n generalizing r with
  | zero =>
    rw [count,one_mul,pow_zero]
    exact pow_le_one₀ a.le p.2
  | succ n ih =>
    cases r with
    | zero => simpa using one_le_pow₀ b (n := n + 1)
    | succ r =>
      rw [count,add_mul]
      refine le_trans (add_le_add (d := (1+C*z)^n * (C*z)) (@ih (r+1)) ?_) ?_
      · exact le_trans (le_of_eq (by rw [pow_succ]; ring))
          (mul_le_mul_of_nonneg_right (@ih r) (mul_nonneg c a.le))
      · rw [pow_succ]; exact le_of_eq (by ring)

theorem log_count_le (c : 0 ≤ C) (p : z ∈ Ioc (0 : ℝ) 1) :
    log (count C n r) ≤ (n : ℝ) * (C * z) - r * log z := by
  have a := p.1
  have b : 0 < count C n r := zero_lt_one.trans_le (count_one c _ _)
  have q := log_le_log (by positivity) (count_bound (n := n) (r := r) c p)
  rw [log_mul b.ne' (by positivity),log_pow,log_pow] at q
  exact le_sub_iff_add_le.mpr (q.trans (mul_le_mul_of_nonneg_left
    (by simpa using log_le_sub_one_of_pos (show 0 < 1 + C * z by positivity)) (Nat.cast_nonneg _)))

end Rati.Condensation.Law.Marginal
