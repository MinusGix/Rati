/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PublishedRows
import Rati.Condensation.ViewScale

/-!
# Uniform bounds on the costs of trimming, correcting and publishing
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r M N : ℕ} {t B C I : ℝ} (a : Scale n r t)

include a

theorem Scale.tilt_le (c : 1 ≤ C) :
    tilt r n C t ≤ √((2*C+4)*modulus t) := by
  have d := zero_le_one.trans c
  have l : 0 < degreeCost r n C := zero_lt_one.trans_le (degree_one d)
  rw [tilt]
  apply sqrt_le_sqrt
  rw [div_le_iff₀ (zero_lt_one.trans_le a.one_n),log_div (by positivity) a.mem.1.ne',
    log_mul two_ne_zero l.ne',degreeCost]
  linarith only [a.log_two,a.log_t,
    a.log_count (C := 2*C) (by positivity) (show r ≤ 2*r by omega)]

theorem Scale.lift_le (c : 1 ≤ C) :
    log (liftCost r n C) ≤ (2 * log C + 4) * (n * modulus t) := by
  have d := zero_lt_one.trans_le c
  have p := zero_lt_one.trans_le (count_one zero_le_two n (r+1))
  rw [liftCost,log_mul (by positivity) p.ne',log_pow,Nat.cast_add,Nat.cast_one]
  have b : (r:ℝ)+1 ≤ 2 * (n * modulus t) := by linarith only [a.one,a.size]
  linarith only [mul_le_mul_of_nonneg_right b (log_nonneg c),
    a.log_count zero_le_two (show r+1 ≤ 2*r by have := a.positive; omega)]

theorem Scale.list_le (M : ℕ) :
    listCost M n r ≤ (M+3:ℝ) * (n * modulus t) := by
  let k := min n r
  have l : 1 ≤ count (M:ℝ) n k := count_one (Nat.cast_nonneg _) _ _
  have u : (listSize M n r:ℝ) ≤ 2 * count (M:ℝ) n k := by
    rw [listSize,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,two_mul]
    exact add_le_add (choose_count (Nat.cast_nonneg _)) l
  unfold listCost
  refine (log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) u).trans ?_
  rw [log_mul two_ne_zero (zero_lt_one.trans_le l).ne']
  linarith only [a.log_two,a.log_count (Nat.cast_nonneg (α := ℝ) M)
    (show k ≤ 2*r by unfold k; omega)]

theorem Scale.reserve_le (m : 0 < M) :
    t * log ((M:ℝ) ^ n + 1) ≤ (1 + log M) * (n * modulus t) := by
  have b : (1:ℝ) ≤ M := by exact_mod_cast m
  have d : (1:ℝ) ≤ (M:ℝ)^n := one_le_pow₀ b
  have p := a.mem.1
  have e := log_le_log (by positivity) (show (M:ℝ)^n + 1 ≤ 2 * M^n by linarith)
  rw [log_mul two_ne_zero (zero_lt_one.trans_le d).ne',log_pow] at e
  have u := mul_le_mul_of_nonneg_left e p.le
  rw [mul_add,← mul_assoc,mul_comm t (n:ℝ),a.ratio] at u
  linarith only [u,mul_le_of_le_one_left (log_nonneg (show (1:ℝ) ≤ 2 by norm_num)) a.le_one,
    a.log_two,mul_le_mul_of_nonneg_right a.size (log_nonneg b)]

end Rati.Condensation.Law.Marginal
