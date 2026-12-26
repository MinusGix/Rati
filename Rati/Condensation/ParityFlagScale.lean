/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWeakSignal

/-!
# The scales of the high-noise comparison

The relevant flag probabilities are close to r, where r (1 - log r) is
the information of the channel. The comparison uses the same noise
interval as the analytic savings estimate.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

/-- A sufficient high-noise range for the exact comparison. -/
def VeryHigh (n : Noise) := corr n ≤ 1 / 32

/-- Logarithm of the inverse flag scale. -/
def depth (n : Noise) := -log (scale n)

/-- Price of a singleton budget in units of joint cost. -/
def price (n : Noise) := information n / depth n

/-- A relative neighborhood of the flag scale. -/
def Close (n : Noise) (x : ℝ) := |x - scale n| ≤ corr n * scale n / 4

variable {n : Noise} {x : ℝ}

theorem info_depth (n : Noise) : information n = scale n * (1 + depth n) := by
  rw [← scale_eq,envelope_eq,depth,sub_eq_add_neg]

theorem depth_pos (n : Noise) : 0 < depth n :=
  neg_pos.mpr (log_neg (scale_mem n).1 (scale_mem n).2)

theorem price_pos (n : Noise) : 0 < price n := div_pos (info_pos n) (depth_pos n)

theorem price_depth (n : Noise) : price n * depth n = information n :=
  div_mul_cancel₀ _ (depth_pos n).ne'

theorem scale_price (n : Noise) : scale n ≤ price n := by
  rw [price,le_div_iff₀ (depth_pos n),info_depth n]
  linarith only [(scale_mem n).1]

namespace VeryHigh
variable (h : VeryHigh n)
include h

theorem weak : corr n ≤ 1 / 32 := h

theorem info : information n ≤ corr n / 32 := by
  linarith only [info_upper n,mul_le_mul_of_nonneg_left h.weak (corr_pos n).le]

theorem tiny : information n ≤ 1 / 1024 := by linarith only [h.info,h.weak]

omit h in
private theorem two_thirds : 2/3 ≤ log 2 := by
  have b := log_le_log (by norm_num) (by norm_num : (24/23 : ℝ)^16 ≤ 2)
  rw [log_pow] at b
  have c := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 24/23)
  norm_num at b c
  linarith

theorem deep : 8 ≤ depth n := by
  have p := (scale_mem n).1
  have step (m : ℕ) (hm : scale n ≤ ((2:ℝ)^m)⁻¹) : m * (2/3 : ℝ) ≤ depth n := by
    have a := log_le_log p hm
    rw [log_inv,log_pow] at a
    unfold depth
    linarith only [a,mul_le_mul_of_nonneg_left two_thirds (Nat.cast_nonneg (α := ℝ) m)]
  have d := step 10 (by norm_num; linarith only [scale_le n,h.tiny])
  have a := h.tiny
  rw [info_depth] at a
  have f : scale n ≤ ((2:ℝ)^12)⁻¹ := by
    norm_num at d ⊢
    linarith only [a,mul_le_mul_of_nonneg_left d p.le]
  have low := step 12 f
  norm_num at low
  exact low

theorem scale_corr : scale n ≤ corr n / 288 := by
  linarith only [h.info,info_depth n,mul_le_mul_of_nonneg_left h.deep (scale_mem n).1.le]

theorem small : scale n ≤ 1 / 9216 := by linarith only [h.scale_corr,h.weak]

theorem price_info : price n ≤ information n :=
  div_le_self (info_pos n).le (by linarith [h.deep])

end VeryHigh

namespace Close
variable (hx : Close n x)
include hx

theorem range : scale n * (1 - corr n / 4) ≤ x ∧ x ≤ scale n * (1 + corr n / 4) := by
  obtain ⟨a,b⟩ := abs_le.mp hx
  constructor <;> linarith

theorem pos : 0 < x :=
  (mul_pos (scale_mem n).1 (sub_pos.mpr (by linarith [corr_lt n]))).trans_le hx.range.1

theorem upper : x ≤ 2 * scale n :=
  hx.range.2.trans (by linarith only [(scale_mem n).1,
    mul_le_mul_of_nonneg_left (corr_lt n).le (scale_mem n).1.le])

theorem lower (h : VeryHigh n) : scale n / 2 ≤ x :=
  le_trans (by linarith only [(scale_mem n).1,
    mul_le_mul_of_nonneg_left h.weak (scale_mem n).1.le]) hx.range.1

theorem mark (h : VeryHigh n) : 2*x ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith only [hx.pos], by linarith only [hx.upper,h.small]⟩

end Close

end Rati.Condensation.NoisyParity.Masks.Weak
