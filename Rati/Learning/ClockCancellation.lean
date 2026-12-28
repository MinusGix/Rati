/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LogClock

/-! # Cancellation of predictable score transforms

The transform with increments Z^k e has a clock growing at most
on the order of (log t)^(3/2). Its time-uniform score bound
therefore gives a negligible contribution after division by log t.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
open Real
variable {m u : ℕ → ℝ}

namespace LogClock
variable (h : LogClock t e)
include h

theorem clock_bound (hz : Controlled t z)
    (hu : ∀ n, u (n + 1) = u n + (z n ^ k * e n) ^ 2) :
    ∀ᶠ n in atTop, u n ≤ 3 * √(log (t n)) * log (t n) := by
  let F (n : ℕ) := u n - 2 * √(log (t n)) * mass (tick e) n
  have he : ∀ᶠ n in atTop, F (n + 1) - F n ≤ 0 * tick e n := by
    filter_upwards [(h.small_power hz (k * 2)).eventually (gt_mem_nhds zero_lt_one)] with n hn
    rw [div_lt_one (sqrt_pos.mpr (h.log_pos n)), pow_mul] at hn
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (log_le_log (h.pos n) (h.mono (Nat.le_succ n)))) zero_le_two)
      (mass_nonneg h.weights.nonneg n)
    have hh := mul_le_mul hn.le (h.tick_ge n) (sq_nonneg _) (sqrt_nonneg _)
    have hi := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (log_le_log (h.pos n)
      (h.mono (Nat.le_succ n)))) (tick_nonneg e n)
    unfold F
    rw [hu, mass_succ, mul_pow]
    linarith only [hh, hm, hi]
  obtain ⟨C, hc⟩ := accumulate he
  have ht := (tendsto_sqrt_atTop.comp h.log_top).atTop_mul_atTop₀ h.log_top
  filter_upwards [hc, ht.eventually (eventually_ge_atTop C)] with n hn hh
  change C ≤ √(log (t n)) * log (t n) at hh
  unfold F at hn
  rw [h.mass_eq] at hn
  linarith only [hh, hn, mul_nonneg (sqrt_nonneg (log (t n))) (h.log_pos 0).le]

omit h in
private theorem ratio_bound {M U L C : ℝ} (hl : 9 ≤ L) (hc : 0 ≤ C)
    (hu : 2 ≤ U) (he : U ≤ 3 * √L * L) (hm : M ^ 2 ≤ U * (C + 3 * log (log U))) :
    (M / L) ^ 2 ≤ 3 * (C + 6 * log L) / √L := by
  have hp := zero_lt_two.trans_le hu
  have hl' : 0 < L := by linarith only [hl]
  have hh : 3 ≤ √L := (Real.le_sqrt (by norm_num) hl'.le).mpr (by linarith only [hl])
  have hs : U ≤ L ^ 2 := by
    refine he.trans ?_
    have hi := mul_le_mul_of_nonneg_right hh (sqrt_nonneg L)
    rw [Real.mul_self_sqrt hl'.le] at hi
    exact (mul_le_mul_of_nonneg_right hi hl'.le).trans_eq (sq _).symm
  have ht := (Real.log_le_self (Real.log_pos (one_lt_two.trans_le hu)).le).trans
    (log_le_log hp hs)
  rw [log_pow, Nat.cast_ofNat] at ht
  have h₁ : 0 ≤ C + 6 * log L := add_nonneg hc
    (mul_nonneg (by norm_num) (log_nonneg (by linarith only [hl])))
  have h₂ := hm.trans ((mul_le_mul_of_nonneg_left (show C + 3 * log (log U) ≤ C + 6 * log L
    by linarith only [ht]) hp.le).trans (mul_le_mul_of_nonneg_right he h₁))
  rw [div_pow]
  refine (div_le_div_of_nonneg_right h₂ (sq_nonneg L)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hl'.le]

theorem negligible (hz : Controlled t z)
    (hu : ∀ n, u (n + 1) = u n + (z n ^ k * e n) ^ 2)
    (hl : ∀ n, 2 ≤ u n) (hc : 0 ≤ c)
    (hm : ∀ n, m n ^ 2 ≤ u n * (c + 3 * log (log (u n)))) :
    Tendsto (fun n => m n / mass (tick e) n) atTop (𝓝 0) := by
  have he := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num :
    (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp h.log_top
  simp only [Real.rpow_one, ← Real.sqrt_eq_rpow] at he
  have h₁ := (tendsto_const_nhds (x := c)).div_atTop (tendsto_sqrt_atTop.comp h.log_top)
  have h₂ := ((h₁.add (he.const_mul 6)).const_mul 3).sqrt
  simp only [mul_zero, add_zero, sqrt_zero] at h₂
  apply h.normalize
  refine squeeze_zero_norm' ?_ h₂
  filter_upwards [h.log_top.eventually (eventually_ge_atTop 9), h.clock_bound hz hu] with n hn he'
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  simp only [Function.comp_apply, ← mul_div_assoc, ← add_div]
  exact ratio_bound hn hc (hl n) he' (hm n)

end LogClock
end Rati.Learning.Occupation
