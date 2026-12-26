/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSpread

/-!
# Charging part of a collision

Use a common tangent to compare probabilities under the conditional
and marginal column laws. The cost of switching between these laws is
bounded by the spread of the flag, without any logarithmic factor.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority
variable {n : Noise} {p y t u r δ : ℝ}

theorem High.miss_log (h : High n) (hy : y ∈ Ioc (0 : ℝ) 0.02) :
    -0.03 ≤ log (1 - (1+corr n)*y) := by
  have s : (1+corr n)*y ≤ 0.028 := by
    linarith only [hy.2,mul_le_mul_of_nonneg_right h.bound hy.1.le]
  have a := (log_miss (mul_nonneg (add_pos zero_lt_one (corr_pos n)).le hy.1.le) s
    (by norm_num)).2
  linarith only [a,s]

private theorem tangent_gap (h : High n) (hy : y ∈ Ioc (0 : ℝ) 0.02)
    (hp : p ∈ Icc ((1 - corr n) * y) ((1 + corr n) * y)) :
    let u := (1+corr n)*y
    binEntropy p + (u-p)*binSlope u ≤ binEntropy u ∧
    binEntropy p - p*binSlope u ∈ Icc (0 : ℝ) (2*p) := by
  let u := (1+corr n)*y
  have a := sub_pos.mpr (corr_lt n)
  have b := add_pos zero_lt_one (corr_pos n)
  have lo := (mul_pos a hy.1).trans_le hp.1
  have up := mul_pos b hy.1
  have l : 0 < 1-u := miss_pos n ⟨hy.1.le,hy.2.trans (by norm_num)⟩
  have z : p ≤ u := hp.2
  have m : 0 < 1-p := by linarith
  have k := Rati.Learning.sub_le_mul_log_div lo.le up.le (fun _ => up.ne')
  have g := Rati.Learning.sub_le_mul_log_div m.le l.le (fun _ => l.ne')
  rw [log_div lo.ne' up.ne'] at k
  rw [log_div m.ne' l.ne'] at g
  change binEntropy p + (u-p)*binSlope u ≤ binEntropy u ∧
    binEntropy p - p*binSlope u ∈ Icc (0 : ℝ) (2*p)
  change p - u ≤ p * (log p - log u) at k
  refine ⟨?_,?_,?_⟩
  · simp only [binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
    linarith only [k,g]
  · simp only [binSlope,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
    linarith only [mul_le_mul_of_nonneg_left (log_le_log lo z) lo.le,
      mul_nonpos_of_nonneg_of_nonpos m.le (log_nonpos m.le (sub_le_self _ lo.le)),
      mul_nonpos_of_nonneg_of_nonpos lo.le (log_nonpos l.le (sub_le_self _ up.le))]
  have v := log_le_log (mul_pos a hy.1) hp.1
  rw [log_mul a.ne' hy.1.ne'] at v
  have d : 1 - log p - binSlope u ≤ 2 := by
    rw [binSlope,show log u = log (1+corr n) + log y from log_mul b.ne' hy.1.ne']
    unfold u
    linarith only [v,h.miss_log hy,h.log_minus,h.log_plus,ln_two.2]
  have f := (entropy_bounds ⟨lo.le,by linarith⟩).2
  rw [envelope_eq] at f
  linarith only [f,mul_le_mul_of_nonneg_left d lo.le]

private theorem split_product {z : ℝ} (r₀ : 0 ≤ r) (r₁ : 0 ≤ 1 - r)
    (lo : z * r ≤ t) (hi : z * (1 - r) ≤ p - t) (pos : 0 ≤ z) :
    z*r*(1-r)*p ≤ t*(p-t) := by
  have a := mul_le_mul_of_nonneg_right lo ((mul_nonneg pos r₁).trans hi)
  have b := mul_le_mul_of_nonneg_left hi ((mul_nonneg pos r₀).trans lo)
  linarith only [mul_le_mul_of_nonneg_right a r₁,mul_le_mul_of_nonneg_right b r₀]

theorem split_chord (h : High n) (hy : y ∈ Ioc (0 : ℝ) 0.02)
    (hr : r ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc ((1 - corr n) * y) ((1 + corr n) * y))
    (lo : (1 - corr n) * (y * r) ≤ t) (lo' : (1 - corr n) * (y * (1 - r)) ≤ p - t)
    (hi : p - t ≤ (1 + corr n) * (y * (1 - r))) (nn : 0 ≤ δ)
    (edge : p = (1 - corr n) * y + δ ∨ p = (1 + corr n) * y - δ) :
    binEntropy p - (1-r)*markCost n y + 0.6*y*r*(1-r) - 2*δ ≤ binEntropy t := by
  let u := (1+corr n)*y
  have a := mul_pos (sub_pos.mpr (corr_lt n)) hy.1
  have pos := a.trans_le hp.1
  have l : p ≤ u := hp.2
  have q : u ≤ 1/2 := by
    unfold u
    linarith only [hy.2,mul_le_mul_of_nonneg_right h.bound hy.1.le]
  have nr := sub_nonneg.mpr hr.2
  rw [← mul_assoc] at lo lo'
  have g := entropy_remainder pos (by linarith) ((mul_nonneg a.le hr.1).trans lo)
    (sub_nonneg.mp ((mul_nonneg a.le nr).trans lo'))
  have rem := split_product hr.1 nr lo lo' a.le
  have d : 0 ≤ binSlope u := sub_nonneg.mpr (log_le_log (pos.trans_le l) (by linarith))
  have drift : -δ ≤ t-p*r := by
    rcases edge with e | e
    · linarith only [lo,congrArg (· * r) e,mul_nonneg nn nr]
    linarith only [hi,congrArg (· * (1-r)) e,mul_nonneg nn hr.1]
  have tg := tangent_gap h hy hp
  have e : -(2*δ)*p ≤ (t-p*r)*(binEntropy p-p*binSlope u) := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_right drift tg.2.1,
      mul_le_mul_of_nonneg_left tg.2.2 nn]
  have net : -(2*δ)*p ≤ (t-p*r)*binEntropy p + (1-r)*p*(binEntropy u-binEntropy p) := by
    unfold u at *
    linarith only [e,mul_le_mul_of_nonneg_left tg.1 (mul_nonneg nr pos.le),
      mul_le_mul_of_nonneg_right hi (mul_nonneg pos.le d)]
  change binEntropy p - (1-r)*binEntropy u + _ - _ ≤ _
  apply le_of_mul_le_mul_left _ pos
  linarith only [g,net,rem,mul_le_mul_of_nonneg_right h.bound
    (mul_nonneg (mul_nonneg (mul_nonneg hy.1.le hr.1) nr) pos.le)]

end Rati.Condensation.NoisyParity.Masks.Weak
