/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignalRate

/-!
# Explicit logarithmic bounds for polynomially many tests
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter Topology

private theorem sample_bound (n N : ℕ) (p : 0 < N) :
    Cover.sampleCost (N ^ n) (precision n) ≤
      3 * log (n + 1 : ℝ) + log (1 + 8 * (2 + (N:ℝ))) := by
  have a : 1 ≤ (N:ℝ) := by exact_mod_cast p
  have b : 0 < (N:ℝ) := by positivity
  have c : 0 ≤ log (2 * (N:ℝ)^n) :=
    log_nonneg (by linarith only [one_le_pow₀ a (n := n)])
  have j : 1 + log (2 * (N:ℝ)^n) ≤ (n + 1 : ℝ) * (2 + (N:ℝ)) := by
    rw [log_mul two_ne_zero (pow_pos b n).ne',log_pow]
    linarith only [log_le_sub_one_of_pos zero_lt_two,b,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos b) (Nat.cast_nonneg n),
      Nat.cast_nonneg (α := ℝ) n]
  rw [Cover.sampleCost,Nat.cast_pow,precision,div_pow,one_pow,one_div,div_inv_eq_mul,
    ← show log ((n + 1 : ℝ)^3) = 3 * log (n+1:ℝ) by rw [log_pow]; norm_num,
    ← log_mul (by positivity) (by positivity)]
  refine log_le_log (by positivity) ?_
  have r : 1 ≤ (n + 1 : ℝ)^3 := one_le_pow₀ (by simp)
  linarith only [r,mul_le_mul_of_nonneg_right j (sq_nonneg ((n:ℝ)+1))]

theorem totalCost_bound (A N n d i k : ℕ) (p : 0 < N) (a : i ≤ (n + 1) ^ d) :
    totalCost A N n i k ≤
      (2 * A + 3 + 2 * (d:ℝ)) * log (n+1:ℝ) +
        (log (1 + 8 * (2 + (N:ℝ))) + 2 * log (k+1:ℝ)) := by
  have b : 1 ≤ (n + 1)^d := Nat.one_le_pow d _ (Nat.succ_pos n)
  have c : i * k + 1 ≤ (n + 1) ^ d * (k+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ a) b
  have g := log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) (Nat.cast_le (α := ℝ) |>.mpr c)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one,
    log_mul (by positivity) (by positivity),log_pow] at g
  unfold totalCost sharedCost
  linarith only [g,sample_bound n N p]

theorem totalCost_small (A N d k : ℕ) (p : 0 < N) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ≤ (n + 1) ^ d, totalCost A N n i k < n * ε := by
  let v := (2 * A + 3 + 2 * (d:ℝ))
  let c := log (1 + 8 * (2 + (N:ℝ))) + 2 * log (k+1:ℝ)
  have u : Tendsto (fun n : ℕ => log n / (n:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have w : Tendsto (fun n : ℕ => (v * log 2 + c) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (u.const_mul v).add w
  rw [mul_zero,add_zero] at t
  filter_upwards [eventually_gt_atTop 0,t.eventually (gt_mem_nhds e)] with n hn h i a
  have b : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have r : 0 < (n:ℝ) := by positivity
  have g : log (n+1:ℝ) ≤ log 2 + log n := by
    rw [← log_mul two_ne_zero r.ne']
    exact log_le_log (by positivity) (by linarith only [b])
  have s : v * log n + (v * log 2 + c) < n * ε := by
    rw [mul_comm (n:ℝ) ε,← div_lt_iff₀ r,add_div,mul_div_assoc]
    exact h
  refine (totalCost_bound A N n d i k p a).trans_lt ?_
  change v * log (n+1:ℝ) + c < _
  linarith only [s,mul_le_mul_of_nonneg_left g (show 0 ≤ v by unfold v; positivity)]

theorem penalty_small (N d : ℕ) (p : 0 < N) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, penalty N d n < n * ε := by
  filter_upwards [totalCost_small (supportSize N d) N 1 N p e] with n h
  exact h _ (by simp)

end Rati.Condensation.TwoReader.Experiment
