/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWeakSignal

/-!
# Information as a function of the correlation

The channel information has second derivative 1/(1-k²). Its lower
bound 1 will also measure how much more a flag costs when it is
spread over both input bits.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

/-- The interval where the rectangle and collision estimates apply. -/
def High (n : Noise) := corr n ≤ 2 / 5

/-- The information in a symmetric binary channel of correlation k. -/
def signal (k : ℝ) := ((1+k) * log (1+k) + (1-k) * log (1-k)) / 2

theorem signal_eq (n : Noise) : signal (corr n) = information n := (info_eq n).symm

/-- A calculus helper for closed intervals where the derivative exists
even at the two endpoints. -/
theorem increasing {f : ℝ → ℝ} {a b : ℝ} (le : a ≤ b)
    (step : ∀ x ∈ Icc a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  have diff (x) (h : x ∈ Icc a b) := (step x h).choose_spec.1.differentiableAt
  obtain ⟨x,hx,e⟩ := exists_deriv_eq_slope f lt
    (fun x h => (diff x h).continuousAt.continuousWithinAt)
    (fun x h => (diff x (Ioo_subset_Icc_self h)).differentiableWithinAt)
  obtain ⟨d,der,pos⟩ := step x (Ioo_subset_Icc_self hx)
  rw [der.deriv] at e
  exact sub_nonneg.mp ((le_div_iff₀ (sub_pos.mpr lt)).mp
    (pos.trans_eq e) |>.trans' (by simp))

private def odds (x : ℝ) := (log (1+x) - log (1-x)) / 2

variable {u v k : ℝ}

private theorem signal_deriv (h : k ∈ Ico (0 : ℝ) 1) : HasDerivAt signal (odds k) k := by
  have a := (hasDerivAt_id' k).const_add 1
  have b := (hasDerivAt_id' k).const_sub 1
  have p : 0 < 1+k := by linarith [h.1]
  have m := sub_pos.mpr h.2
  refine (((a.mul (a.log p.ne')).add (b.mul (b.log m.ne'))).div_const 2).congr_deriv ?_
  unfold odds
  field_simp
  ring

private theorem odds_deriv (h : k ∈ Ico (0 : ℝ) 1) :
    HasDerivAt odds (1 / (1-k^2)) k := by
  have p : 0 < 1+k := by linarith [h.1]
  have m := sub_pos.mpr h.2
  have a := ((hasDerivAt_id' k).const_add 1).log p.ne'
  have b := ((hasDerivAt_id' k).const_sub 1).log m.ne'
  refine ((a.sub b).div_const 2).congr_deriv ?_
  rw [show 1-k^2 = (1+k)*(1-k) by ring]
  field_simp
  ring

private theorem odds_lower (h : k ∈ Ico (0 : ℝ) 1) : k ≤ odds k := by
  have s : odds 0 - 0 ≤ odds k - k := by
    apply increasing (f := fun x => odds x - x) h.1
    intro x hx
    refine ⟨_,(odds_deriv ⟨hx.1,hx.2.trans_lt h.2⟩).sub (hasDerivAt_id' x),sub_nonneg.mpr ?_⟩
    rw [le_div_iff₀ (by nlinarith [hx.1,hx.2.trans_lt h.2] : 0 < 1-x^2)]
    nlinarith
  exact sub_nonneg.mp (show 0 ≤ odds k - k by simpa [odds] using s)

/-- Losing a fraction of the correlation has at least its quadratic cost. -/
theorem signal_gap (hu : 0 ≤ u) (hv : v < 1) (le : u ≤ v) :
    (v^2-u^2)/2 ≤ signal v - signal u := by
  have s : signal u - u^2/2 ≤ signal v - v^2/2 := by
    apply increasing (f := fun x => signal x - x^2/2) le
    intro x hx
    have h : x ∈ Ico (0 : ℝ) 1 := ⟨hu.trans hx.1,hx.2.trans_lt hv⟩
    refine ⟨_,(signal_deriv h).sub (((hasDerivAt_id' x).pow 2).div_const 2),?_⟩
    norm_num
    linarith only [odds_lower h]
  linarith only [s]

theorem info_lower (n : Noise) : corr n ^ 2 / 2 ≤ information n := by
  have a := signal_gap (le_refl 0) (corr_lt n) (corr_pos n).le
  rw [signal_eq] at a
  simpa [signal] using a

private theorem odds_upper (h : k ∈ Icc (0 : ℝ) (2 / 5)) :
    odds k ≤ k + 2/5*k^3 := by
  have s : 0 + 2/5*(0 : ℝ)^3 - odds 0 ≤ k + 2/5*k^3 - odds k := by
    apply increasing (f := fun x => x + 2/5*x^3 - odds x) h.1
    intro x hx
    have hi := hx.2.trans h.2
    have sq : x^2 ≤ 4/25 := by nlinarith [hx.1]
    have d := hasDerivAt_id' x
    refine ⟨_,(d.add ((d.pow 3).const_mul (2 / 5))).sub (odds_deriv ⟨hx.1,by linarith⟩),
      sub_nonneg.mpr ?_⟩
    rw [div_le_iff₀ (by linarith : 0 < 1-x^2)]
    norm_num
    linarith only [sq_nonneg x,mul_le_mul_of_nonneg_right sq (sq_nonneg x)]
  have a : odds 0 = 0 := by simp [odds]
  rw [a] at s
  linarith

variable {n : Noise}

namespace High
variable (h : High n)
include h

theorem bound : corr n ≤ 2 / 5 := h

theorem info : information n ≤ 25/48 * corr n ^ 2 := by
  have s : (0 : ℝ)^2/2 + 0^4/10 - signal 0 ≤ corr n ^ 2/2 + corr n ^ 4/10 - signal (corr n) := by
    apply increasing (f := fun x => x^2/2 + x^4/10 - signal x) (corr_pos n).le
    intro x hx
    have hi := hx.2.trans h.bound
    have d := hasDerivAt_id' x
    refine ⟨_,(((d.pow 2).div_const 2).add ((d.pow 4).div_const 10)).sub
      (signal_deriv ⟨hx.1,by linarith⟩),?_⟩
    norm_num
    linarith only [odds_upper ⟨hx.1,hi⟩]
  rw [signal_eq,show signal 0 = 0 by simp [signal]] at s
  have sq : corr n ^ 2 ≤ 4/25 := by nlinarith [corr_pos n,h.bound]
  linarith only [s,sq_nonneg (corr n),mul_le_mul_of_nonneg_right sq (sq_nonneg (corr n))]

theorem cap : information n ≤ 1 / 12 := by nlinarith [h.info,h.bound,corr_pos n]

end High

theorem ln_two : (0.693 : ℝ) ≤ log 2 ∧ log 2 ≤ 0.6932 := by
  have h := sum_range_sub_log_div_le (by norm_num : |(1/3 : ℝ)| < 1) 5
  rw [show (1 + (1/3 : ℝ))/(1-1/3) = 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

theorem High.log_plus (h : High n) : log (1 + corr n) ≤ log 2 / 2 := by
  have kp := corr_pos n
  have s := log_le_log (by positivity)
    (show (1 + corr n)^2 ≤ 2 by nlinarith [h.bound,corr_pos n])
  rw [log_pow] at s
  norm_num at s
  linarith

theorem High.log_minus (h : High n) : -0.52 ≤ log (1 - corr n) := by
  have t := log_le_log (by positivity)
    (show (5/3 : ℝ)^4 ≤ 2^3 by norm_num)
  rw [log_pow,log_pow] at t
  norm_num at t
  have a := log_le_log (by norm_num) (show (5/3 : ℝ)⁻¹ ≤ 1 - corr n by
    norm_num
    linarith only [h.bound])
  rw [log_inv] at a
  linarith only [a,t,ln_two.2]

/-- Even if the silent half of a flagged row takes every available
low-density cell, its entropy and log likelihood still pay half a nat
per unit of silent mass. -/
theorem half_margin (n : Noise) :
    1/2 ≤ log 2 + (1 - corr n)*log (1 - corr n) + corr n*log (1 + corr n) := by
  have a := log_le_log (by positivity) (show (4/3 : ℝ)^12 ≤ 2^5 by norm_num)
  rw [log_pow,log_pow] at a
  norm_num at a
  have p := add_pos zero_lt_one (corr_pos n)
  have t := log_le_sub_one_of_pos (div_pos p (by norm_num : (0 : ℝ) < 4/3))
  rw [log_div p.ne' (by norm_num)] at t
  linarith only [a,t,info_lower n,info_eq n,ln_two.1,sq_nonneg (corr n - 3/8)]

end Rati.Condensation.NoisyParity.Masks.Weak
