/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAxis

/-!
# An entropy scale near independent reports

At small correlation the natural probability scale is the inverse of
x ↦ x (1 - log x), evaluated at the mutual information. Both the inverse
and the finite error estimates below are independent of the mask laws.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

def corr (n : Noise) := 1 - 2 * n.p

def information (n : Noise) := log 2 - binEntropy n.p

variable (n : Noise)

theorem corr_pos : 0 < corr n := by unfold corr; linarith [n.small]

theorem corr_lt : corr n < 1 := by unfold corr; linarith [n.pos]

theorem info_pos : 0 < information n :=
  sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith [n.small]))

theorem info_eq :
    information n = ((1 + corr n) * log (1 + corr n) +
      (1 - corr n) * log (1 - corr n)) / 2 := by
  rw [show 1 + corr n = 2 * (1 - n.p) by unfold corr; ring,
    show 1 - corr n = 2 * n.p by unfold corr; ring,
    log_mul two_ne_zero (by linarith [n.small]), log_mul two_ne_zero n.pos.ne',
    information, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  ring

theorem info_upper : information n ≤ corr n ^ 2 := by
  have a : 0 < 1 + corr n := by linarith [corr_pos n]
  have b : 0 < 1 - corr n := by linarith [corr_lt n]
  rw [info_eq]
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos a) a.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos b) b.le]

theorem mul_log_lower {x : ℝ} (h : 0 < x) : x - 1 ≤ x * log x := by
  have a := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos h) h.le
  rwa [mul_sub, mul_one, mul_inv_cancel₀ h.ne'] at a

private theorem sqrt_lower {x : ℝ} (h : 0 < x) :
    x - 1 + (√x - 1)^2 ≤ x * log x := by
  have a := mul_le_mul_of_nonneg_left (mul_log_lower (sqrt_pos_of_pos h)) (sqrt_nonneg x)
  rw [← mul_assoc, mul_self_sqrt h.le, log_sqrt h.le] at a
  linarith only [a, sq_sqrt h.le]

theorem corr_sq_le : corr n ^ 2 ≤ 4 * information n := by
  have a : 0 < 1 + corr n := by linarith [corr_pos n]
  have b : 0 < 1 - corr n := by linarith [corr_lt n]
  let u := √(1 + corr n)
  let v := √(1 - corr n)
  have p : u^2 = 1 + corr n := sq_sqrt a.le
  have q : v^2 = 1 - corr n := sq_sqrt b.le
  have d : (u + v)^2 ≤ 4 := by linarith only [sq_nonneg (u-v),p,q]
  have eq : (u + v)^2 * (u - v)^2 = 4 * corr n ^ 2 := by
    rw [← mul_pow, show (u + v) * (u - v) = 2 * corr n by linarith only [p,q]]
    ring
  have g := mul_le_mul_of_nonneg_right d (sq_nonneg (u-v))
  rw [eq] at g
  rw [info_eq]
  linarith only [g, sqrt_lower a, sqrt_lower b, sq_nonneg (u+v-2)]

/-- Leading entropy including the linear term. -/
def envelope (x : ℝ) := x + negMulLog x

theorem envelope_eq (x : ℝ) : envelope x = x * (1 - log x) := by
  rw [envelope, negMulLog]
  ring

theorem envelope_gap {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v-u) * -log v ≤ envelope v - envelope u := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hv hu)) hu.le
  rw [log_div hv.ne' hu.ne', mul_sub u (v/u), mul_div_cancel₀ _ hu.ne'] at h
  rw [envelope_eq, envelope_eq]
  linarith only [h]

theorem entropy_bounds {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    envelope x - x^2 ≤ binEntropy x ∧ binEntropy x ≤ envelope x := by
  rcases hx.2.eq_or_lt with h | h
  · subst x
    norm_num [envelope]
  have p := sub_pos.mpr h
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, envelope]
  unfold negMulLog
  constructor <;> linarith only [mul_log_lower p,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos p) p.le]

theorem log_small {x : ℝ} (hx : 0 < x) (h : x ≤ 1 / 4) : log x ≤ -1 := by
  have a := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have b := log_le_log hx (show x ≤ (2^2)⁻¹ by norm_num; linarith)
  rw [log_inv, log_pow] at b
  norm_num at a b
  linarith

theorem info_lt : information n < 1 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  unfold information
  linarith [binEntropy_pos n.pos (by linarith [n.small])]

private theorem scale_exists : ∃ x ∈ Ioo (0 : ℝ) 1, envelope x = information n := by
  have cont : Continuous envelope := continuous_id.add continuous_negMulLog
  exact intermediate_value_Ioo zero_le_one cont.continuousOn
    (show information n ∈ Ioo (envelope 0) (envelope 1) by
      simpa [envelope] using And.intro (info_pos n) (info_lt n))

/-- The unique solution of r (1 - log r) = I in (0,1). -/
def scale := (scale_exists n).choose

theorem scale_mem : scale n ∈ Ioo (0 : ℝ) 1 := (scale_exists n).choose_spec.1

theorem scale_eq : envelope (scale n) = information n := (scale_exists n).choose_spec.2

theorem scale_le : scale n ≤ information n := by
  rw [← scale_eq n, envelope]
  exact le_add_of_nonneg_right (negMulLog_nonneg (scale_mem n).1.le (scale_mem n).2.le)

theorem scale_unique {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (eq : envelope x = information n) :
    x = scale n := by
  have inc {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
      (lt : a < b) : envelope a < envelope b :=
    sub_pos.mp ((mul_pos (sub_pos.mpr lt) (neg_pos.mpr (log_neg hb.1 hb.2))).trans_le
      (envelope_gap ha.1 hb.1))
  rcases lt_trichotomy x (scale n) with lt | e | gt
  · exact ((inc hx (scale_mem n) lt).ne (eq.trans (scale_eq n).symm)).elim
  · exact e
  · exact ((inc (scale_mem n) hx gt).ne ((scale_eq n).trans eq.symm)).elim

end Rati.Condensation.NoisyParity.Masks.Weak
