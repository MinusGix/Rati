/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateBinary

/-!
# Zeroing an estimate when no counterexample was observed

On a constant negative sample, smooth the fraction of positive
examples with the other label. Report zero if this fraction
is zero. The risk differs from the affine rule by one term.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
open Set Real Filter Topology ProbDist CountSimulation

variable {n : ℕ} {b t : ℝ}

def linear (b : ℝ) (v : Word n) := b + ((1-2*b)/n) * count v

def corrected (b : ℝ) (v : Word n) :=
  if v = fixed false n then 0 else linear b v

def slack (b : ℝ) (n : ℕ) := 4*b^2 - (1-2*b)^2/n

theorem base_error (Q : ProbDist Bool ℝ) (hn : 0 < n) (b : ℝ) :
    CoinRisk.loss Q (linear b (n:=n)) = b^2 - slack b n * coinVar (Q true) := by
  let c := (1-2*b)/(n:ℝ)
  let a := b*(1-2*Q true)
  have h : c*n = 1-2*b := div_mul_cancel₀ _ (by positivity)
  have he (v : Word n) :
      (linear b v-Q true)^2 =
        a^2 + (2*a*c)*(count v - n*Q true) + c^2*(count v - n*Q true)^2 := by
    have hl : linear b v-Q true = a+c*(count v-n*Q true) := by
      change b + c*count v-Q true = _
      rw [mul_sub,← mul_assoc,h]
      unfold a
      ring
    rw [hl]
    ring
  unfold CoinRisk.loss
  simp_rw [he]
  rw [expect_add,expect_add,expect_const_mul,expect_const_mul,expect_const,
    count_variance,expect_sub,expect_const,count_mean,sub_self,mul_zero,add_zero]
  unfold c a slack coinVar
  field_simp
  ring

theorem error (Q : ProbDist Bool ℝ) (hn : 0 < n) (b : ℝ) :
    CoinRisk.loss Q (corrected b (n:=n)) = b^2 - slack b n * coinVar (Q true) +
      (1-Q true)^n * (b*(2*Q true-b)) := by
  have he (v : Word n) :
      (corrected b v-Q true)^2 = (linear b v-Q true)^2 +
        if v = fixed false n then b*(2*Q true-b) else 0 := by
    by_cases h : v = fixed false n
    · simp [h,corrected,linear,fixed,hit,count]
      ring
    simp [corrected,h]
  rw [← base_error Q hn]
  unfold CoinRisk.loss
  simp_rw [he]
  rw [expect_add]
  congr 1
  simp [expect,fixed,complement]

theorem decay (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((k:ℝ)+1)*y*x^k ≤ (x+y)^(k+1) := by
  have h (j : ℕ) : x^j + j*y*x^(j-1) ≤ (x+y)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      cases j with
      | zero => simp
      | succ j =>
        have ht := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
        simp only [Nat.succ_sub_one,Nat.cast_succ] at ht ⊢
        rw [pow_succ (x+y)]
        rw [pow_succ x, pow_succ x]
        rw [pow_succ x] at ht
        have hn : 0 ≤ (j+1:ℝ)*y^2*x^j := by positivity
        linarith only [ht,hn]
  have hh := h (k+1)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hh
  exact (le_add_of_nonneg_left (pow_nonneg hx _)).trans hh

theorem small_error (Q : ProbDist Bool ℝ) (hn : 0 < n) (hb : 0 < b)
    (hs : 4 * (1 - b / 2) ^ n ≤ n * slack b n) (hu : b ≤ 1) :
    CoinRisk.loss Q (corrected b (n:=n)) ≤ b^2 := by
  rw [error Q hn]
  have hx := sub_nonneg.mpr (Q.le_one true)
  have hp : 0 ≤ 1-b/2 := by linarith
  have hh : 0 ≤ slack b n := nonneg_of_mul_nonneg_right
    (le_trans (by positivity) hs) (by positivity)
  rcases le_total (2*Q true) b with h|h
  · have ht := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx n)
      (mul_nonpos_of_nonneg_of_nonpos hb.le (sub_nonpos.mpr h))
    exact (add_le_of_nonpos_right ht).trans (sub_le_self _
      (mul_nonneg hh (mul_nonneg (Q.nonneg true) hx)))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h₁ := decay k hx (show 0 ≤ Q true-b/2 by linarith only [h])
  rw [show 1-Q true+(Q true-b/2) = 1-b/2 by ring] at h₁
  simp only [Nat.succ_eq_add_one,Nat.cast_add,Nat.cast_one] at hs
  have hc : ((k:ℝ)+1) * 4 * (Q true-b/2) * (1-Q true)^k ≤
      ((k:ℝ)+1) * slack b (k+1) := by linarith only [h₁,hs]
  rw [mul_assoc _ 4, mul_assoc, mul_assoc] at hc
  have hz := le_of_mul_le_mul_left hc (show 0 < (k:ℝ)+1 by positivity)
  have hm := mul_le_mul_of_nonneg_right hz (mul_nonneg (Q.nonneg true) hx)
  have ht := mul_nonneg (sq_nonneg (2*Q true-b)) (pow_nonneg hx (k+1))
  unfold coinVar
  rw [pow_succ _ k] at ht ⊢
  linarith only [ht,hm]

end Rati.Learning.SampleConversion.BinarySource.Calibration.Binary
