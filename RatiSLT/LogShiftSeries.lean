/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogDerivative
import RatiSLT.LogShiftTail
import Rati.Learning.DerivativeRatio

/-! # The inverse-power expansion of the shifted Gaussian log moment

Truncate the formal solution of u' = 1 - z u for half the
derivative. Multiplication by the Gaussian partition function
isolates the first omitted term in the derivative identity.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology
open ProbabilityTheory Real
variable {x y z : ℝ}

namespace LogExpansion

def coeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => (2 * n + 1 : ℕ) * coeff n

def slope : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => slope n x + coeff n / x ^ (2 * n + 1)

def shift : ℕ → ℝ → ℝ
  | 0, x => 2 * log x
  | n + 1, x => shift n x - (coeff (n + 1) / (n + 1 : ℕ)) / x ^ (2 * (n + 1))

theorem power_deriv (k : ℕ) (a : ℝ) (hx : 0 < x) :
    HasDerivAt (fun z => a / z ^ k) (-((k : ℝ) * a) / x ^ (k + 1)) x := by
  cases k with
  | zero => simpa using hasDerivAt_const x a
  | succ k =>
    have hd := (hasDerivAt_const x a).fun_div (hasDerivAt_pow (k + 1) x) (by positivity)
    convert hd using 1
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
    ring

theorem slope_deriv (n : ℕ) (hx : 0 < x) :
    HasDerivAt (slope n) (1 - x * slope n x - coeff n / x ^ (2 * n)) x := by
  induction n with
  | zero => simpa [coeff, slope] using hasDerivAt_const x (0 : ℝ)
  | succ n ih =>
    convert ih.fun_add (power_deriv (2 * n + 1) (coeff n) hx) using 1
    · rfl
    rw [slope, coeff, Nat.mul_succ, pow_succ (n := 2 * n)]
    field_simp
    ring

theorem shift_deriv (n : ℕ) (hx : 0 < x) :
    HasDerivAt (shift n) (2 * slope (n + 1) x) x := by
  induction n with
  | zero =>
    convert ((hasDerivAt_id' x).log hx.ne').const_mul 2 using 1
    · rfl
    simp [slope, coeff]
  | succ n ih =>
    convert ih.fun_sub (power_deriv (2 * (n + 1)) (coeff (n + 1) / (n + 1 : ℕ)) hx) using 1
    · rfl
    rw [slope, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
    ring

theorem shift_limit (n : ℕ) :
    Tendsto (fun z => logShift z - shift n z) atTop (𝓝 0) := by
  induction n with
  | zero => exact logShift_tail
  | succ n ih =>
    have hh := ih.add ((tendsto_const_nhds (x := coeff (n + 1) / (n + 1 : ℕ))).div_atTop
      (tendsto_pow_atTop (by omega : 2 * (n + 1) ≠ 0)))
    rw [add_zero] at hh
    refine hh.congr fun z => ?_
    rw [shift, sub_sub_eq_add_sub]
    ring

theorem mass_div_top (k : ℕ) : Tendsto (fun x => mass x / x ^ k) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_div_pow_atTop k)
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hp := zero_lt_two.trans_le hx
  refine div_le_div_of_nonneg_right ?_ (pow_nonneg hp.le _)
  have hb : 1 ≤ √(2 * π) := Real.one_le_sqrt.mpr (by linarith only [Real.two_le_pi])
  exact (exp_le_exp.mpr (show x ≤ x ^ 2 / 2 by
    linarith only [mul_le_mul_of_nonneg_right hx hp.le])).trans
      (le_mul_of_one_le_left (exp_pos _).le hb)

theorem mass_div_deriv (k : ℕ) (hx : 0 < x) :
    HasDerivAt (fun z => mass z / z ^ (k + 1))
      (mass x / x ^ k * (1 - (k + 1 : ℕ) / x ^ 2)) x := by
  convert (mass_deriv x).fun_div (hasDerivAt_pow (k + 1) x) (by positivity) using 1
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem residual_deriv (n : ℕ) (hx : 0 < x) :
    HasDerivAt (fun z => mass z * (logSlope z - slope n z))
      (mass x / x ^ (2 * n) * coeff n) x := by
  convert (mass_deriv x).fun_mul ((logSlope_deriv x).fun_sub (slope_deriv n hx)) using 1
  ring

theorem slope_limit (n : ℕ) :
    Tendsto (fun x => x ^ (2 * n + 1) * (logSlope x - slope n x)) atTop (𝓝 (coeff n)) := by
  let k := 2 * n
  let D := fun x : ℝ => 1 - (k + 1 : ℕ) / x ^ 2
  have hd : Tendsto D atTop (𝓝 1) := by
    have he := ((tendsto_const_nhds (x := ((k + 1 : ℕ) : ℝ))).div_atTop
      (tendsto_pow_atTop (by decide : 2 ≠ 0))).const_sub 1
    rw [sub_zero] at he
    exact he
  have hp := (eventually_gt_atTop (0 : ℝ)).and (hd.eventually (lt_mem_nhds zero_lt_one))
  have he := Rati.Learning.tendsto_ratio_of_deriv
    (hp.mono fun x hx => residual_deriv n hx.1)
    (hp.mono fun x hx => mass_div_deriv k hx.1)
    (hp.mono fun x hx => mul_pos (div_pos (mass_pos x) (pow_pos hx.1 _)) hx.2)
    (mass_div_top (k + 1)) (c := coeff n)
  have hg := (tendsto_const_nhds (x := coeff n)).div hd one_ne_zero
  rw [div_one] at hg
  specialize he (hg.congr' ?_)
  · filter_upwards [hp] with x hx
    exact (mul_div_mul_left _ _ (div_pos (mass_pos x) (pow_pos hx.1 k)).ne').symm
  refine he.congr fun x => ?_
  rw [div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ (mass_pos _).ne', mul_comm]

/-- Every finite truncation has the claimed first omitted term. The
series is asymptotic and there is no convergence assumption on it. -/
theorem shift_asymptotic (n : ℕ) :
    Tendsto (fun z => z ^ (2 * (n + 1)) * (logShift z - shift n z)) atTop
      (𝓝 (-(coeff (n + 1) / (n + 1 : ℕ)))) := by
  let k := 2 * (n + 1)
  have hp := eventually_gt_atTop (0 : ℝ)
  have hk : k ≠ 0 := by unfold k; omega
  have hg := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop hk)
  have he := HasDerivAt.lhopital_zero_atTop
    (hp.mono fun x hx => (logShift_deriv x).fun_sub (shift_deriv n hx))
    (hp.mono fun x hx => power_deriv k 1 hx)
    (hp.mono fun x hx => by
      have : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity))
    (shift_limit n) hg (l := 𝓝 (-(coeff (n + 1) / (n + 1 : ℕ))))
  have hs := (slope_limit (n + 1)).div_const ((n + 1 : ℕ) : ℝ)
  specialize he (hs.neg.congr' ?_)
  · filter_upwards [hp] with x hx
    dsimp only [k]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  refine he.congr fun z => ?_
  rw [div_div_eq_mul_div, div_one, mul_comm]

theorem first_term :
    Tendsto (fun z => z ^ 2 * (logShift z - 2 * log z)) atTop (𝓝 (-1)) := by
  simpa only [coeff, shift, Nat.mul_zero, Nat.zero_add, Nat.cast_one, mul_one, div_one,
    Nat.mul_one] using shift_asymptotic 0

end LogExpansion
end Rati.SLT.DiscountProbe.Local
