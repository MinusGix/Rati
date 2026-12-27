/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ViewComplexity

/-!
# Price of estimating the probability of every state word
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r M N : ℕ} {t B C I : ℝ} (a : Scale n r t)

def sampleConstant (N : ℕ) := 1 + 32 * (2 + (N:ℝ))

theorem sampleConstant_one (N : ℕ) : 1 ≤ sampleConstant N :=
  le_add_of_nonneg_right (by positivity)

include a

private theorem magnitude (m : 0 < N) :
    1 + log (2 * (N:ℝ)^n) ≤ n * (2 + (N:ℝ)) := by
  have v : 0 < (N:ℝ) := by positivity
  rw [log_mul two_ne_zero (by positivity),log_pow]
  linarith only [a.one_n,log_le_sub_one_of_pos zero_lt_two,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos v) (Nat.cast_nonneg (α := ℝ) n)]

private theorem budget (c : 1 ≤ C) (m : 0 < N) :
    Cover.sampleCost (N ^ n) (precision r n C t) ≤
      log (sampleConstant N * n * (liftCost r n C / t)^2) := by
  have v : 1 ≤ (N:ℝ) := by exact_mod_cast m
  have p := a.mem.1
  have u : 1 ≤ liftCost r n C := lift_one c
  let L := liftCost r n C / t
  have q : 1 ≤ L := (one_le_div p).mpr (a.le_one.trans u)
  have l : 1 ≤ (n:ℝ) * L^2 := one_le_mul_of_one_le_of_one_le a.one_n (one_le_pow₀ q)
  have j : 0 ≤ log (2 * (N:ℝ)^n) :=
    log_nonneg (by linarith only [one_le_pow₀ v (n := n)])
  have g : 0 < precision r n C t := by unfold precision; positivity
  rw [Cover.sampleCost,Nat.cast_pow]
  refine log_le_log (by positivity) ?_
  have e : 8 * (1 + log (2 * (N:ℝ)^n)) / precision r n C t ^ 2 =
      32 * (1 + log (2 * (N:ℝ)^n)) * L^2 := by
    have f := zero_lt_one.trans_le u
    unfold precision L
    field_simp
    ring
  rw [e]
  change _ ≤ sampleConstant N * n * L^2
  unfold sampleConstant
  linarith only [l,mul_le_mul_of_nonneg_right (magnitude a m) (sq_nonneg L)]

theorem Scale.sample_le (c : 1 ≤ C) (m : 0 < N) :
    Cover.sampleCost (N ^ n) (precision r n C t) ≤
      (log (sampleConstant N) + 11 + 4 * log C) * (n * modulus t) := by
  have v := zero_lt_one.trans_le (sampleConstant_one N)
  have p := zero_lt_one.trans_le a.one_n
  have u := zero_lt_one.trans_le (lift_one (r := r) (n := n) c)
  have g := a.mem.1
  refine (budget a c m).trans ?_
  rw [log_mul (by positivity) (by positivity),log_mul v.ne' p.ne',log_pow,
    log_div u.ne' g.ne',Nat.cast_ofNat]
  linarith only [a.lift_le c,a.log_n,a.log_t,
    le_mul_of_one_le_right (log_nonneg (sampleConstant_one N)) a.one]

end Rati.Condensation.Law.Marginal
