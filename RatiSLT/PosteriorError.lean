/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreRemainder

/-! # All-record error in the direct posterior squared reward

Choose a test function adapted to the score that vanishes at both
endpoints. Its posterior score identity cancels the first moment.
The remaining error is controlled by a fourth moment.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {g h : ℝ → ℝ} {x : ℝ}

theorem residual_mean (d : ι → ℝ) (a : ι → Bool) :
    average d a (residual d a) = time d * directCost (likelihood d a) - (1 + tilt d a ^ 2) := by
  have hf : Continuous (test d a) := by unfold test; fun_prop
  have hg : Continuous (testDeriv d a) := by unfold testDeriv; fun_prop
  have hd (x) : HasDerivAt (test d a) (testDeriv d a x) x := by
    unfold test testDeriv
    convert ((hasDerivAt_id' x).add_const (score d 0 a / time d)).mul
      ((hasDerivAt_pow 2 x).const_sub 1) using 1
    norm_num
    ring
  have h := stein d a hf hg hd
  rw [show test d a 1 = 0 by simp [test], show test d a (-1) = 0 by simp [test],
    zero_mul, zero_mul, sub_zero, zero_div, zero_div] at h
  have hj : Continuous (fun x : ℝ => time d * x ^ 2) := by fun_prop
  have hu : Continuous (fun x => testDeriv d a x + test d a x * score d x a) :=
    hg.add (hf.mul (continuous_score d a))
  have hv : Continuous (fun x : ℝ => 1 + tilt d a ^ 2 - time d * x ^ 2) :=
    continuous_const.sub hj
  unfold residual
  rw [average_sub _ _ hu hv, h, average_sub _ _ continuous_const hj,
    average_const, average_mul, zero_sub, neg_sub]
  rfl

def polynomial (z : ℝ) := 10 * ((1 + z ^ 2) ^ 2 + momentBound 2 z ^ 2)

theorem square_error (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) :
    time d * |time d * directCost (likelihood d a) - (1 + tilt d a ^ 2)| ≤
      polynomial (tilt d a) := by
  have ht := time_pos d
  have hf : Continuous (residual d a) := by
    have := continuous_score d a
    unfold residual test testDeriv
    fun_prop
  rw [← residual_mean]
  refine (mul_le_mul_of_nonneg_left (average_abs _ _ _) ht.le).trans ?_
  rw [← average_mul]
  have hc : Continuous (fun x : ℝ => time d ^ 2 * x ^ (2 * 2)) := by fun_prop
  have hu : average d a (fun x => time d * |residual d a x|) ≤
      average d a (fun x => 10 * ((1 + tilt d a ^ 2) ^ 2 + time d ^ 2 * x ^ (2 * 2))) := by
    refine average_mono _ _ (by fun_prop) (by fun_prop) fun x hx => ?_
    rw [pow_mul, ← mul_pow]
    exact residual_bound hd a hx
  refine hu.trans ?_
  rw [average_mul, average_add _ _ continuous_const hc, average_const, average_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (even_bound hd a 2)) (by norm_num)

end Rati.SLT.DiscountProbe.Local
