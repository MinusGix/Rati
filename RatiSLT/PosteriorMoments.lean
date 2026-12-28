/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorStein

/-! # All even direct posterior moments on a fixed record -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {g h : ℝ → ℝ} {x : ℝ}

def penalty (z : ℝ) := 4 * curvature + z ^ 2 / (2 * curvature)

theorem penalty_pos (z : ℝ) : 0 < penalty z := by
  have := curvature_pos
  unfold penalty
  positivity

theorem tilt_sq (d : ι → ℝ) (a : ι → Bool) :
    tilt d a ^ 2 = score d 0 a ^ 2 / time d := by
  rw [tilt, div_pow, root_sq]

theorem score_upper (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (hx : |x| ≤ 1) :
    x * score d x a ≤ penalty (tilt d a) - curvature / 2 * time d * x ^ 2 := by
  have ht := time_pos d
  have hs : score d 0 a ^ 2 ≤ tilt d a ^ 2 * time d := by
    rw [tilt_sq, div_mul_cancel₀ _ ht.ne']
  have hv := (score_product_bounds (z := x) curvature_pos ht hs).2
  have hl := score_decrease hd (by simp : |(0 : ℝ)| ≤ 1) hx a
  rw [sub_zero] at hl
  have hk : curvature * x ^ 2 ≤ curvature := mul_le_of_le_one_right curvature_pos.le
    (by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2)
  unfold penalty time
  unfold time at hv
  linarith only [hk, hl, hv, curvature_pos,
    mul_nonneg (mul_nonneg curvature_pos.le (strength_nonneg d)) (sq_nonneg x)]

def evenMoment (d : ι → ℝ) (a : ι → Bool) (m : ℕ) :=
  average d a (fun x => x ^ (2 * m))

theorem even_zero (d : ι → ℝ) (a : ι → Bool) : evenMoment d a 0 = 1 := by
  simp only [evenMoment, mul_zero, pow_zero, average_const]

theorem even_step (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (m : ℕ) :
    curvature / 2 * time d * evenMoment d a (m + 1) ≤
      ((2 * m + 1 : ℕ) + penalty (tilt d a)) * evenMoment d a m := by
  let j := 2 * m + 1
  let f := fun x : ℝ => x ^ j
  let g := fun x : ℝ => (j : ℝ) * x ^ (2 * m)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h := stein d a hf hg (fun x => hasDerivAt_pow j x)
  have h₀ : 0 ≤ average d a (fun x => g x + f x * score d x a) := by
    have hp := direct_pos (continuous_likelihood d a) (likelihood_pos d a)
    rw [h, show f 1 = 1 by simp [f], show f (-1) = -1 by
      simp [f, j, pow_add, pow_mul]]
    have := likelihood_pos d a 1
    have := likelihood_pos d a (-1)
    rw [neg_one_mul, sub_neg_eq_add]
    positivity
  let A := fun x : ℝ => ((j : ℝ) + penalty (tilt d a)) * x ^ (2 * m)
  let B := fun x : ℝ => curvature / 2 * time d * x ^ (2 * (m + 1))
  have ha : Continuous A := by unfold A; fun_prop
  have hb : Continuous B := by unfold B; fun_prop
  have hu : 0 ≤ average d a (fun x => A x - B x) := by
    refine h₀.trans (average_mono _ _ (hg.add (hf.mul (continuous_score _ _))) (ha.sub hb)
      fun x hx => ?_)
    have hn : 0 ≤ x ^ (2 * m) := by rw [pow_mul]; positivity
    have hl := mul_le_mul_of_nonneg_left (score_upper hd a hx) hn
    unfold A B f g j
    rw [pow_succ, Nat.mul_add, Nat.mul_one, pow_add]
    linarith only [hl]
  rw [average_sub _ _ ha hb] at hu
  unfold A B at hu
  rw [average_mul, average_mul] at hu
  exact sub_nonneg.mp hu

def momentBound (m : ℕ) (z : ℝ) :=
  (((2 * m + 1 : ℕ) : ℝ) + penalty z) / (curvature / 2)

theorem even_nonneg (d : ι → ℝ) (a : ι → Bool) (m : ℕ) : 0 ≤ evenMoment d a m := by
  refine div_nonneg (div_nonneg (integral_nonneg fun x => ?_) zero_le_two)
    (direct_pos (continuous_likelihood d a) (likelihood_pos d a)).le
  exact mul_nonneg (by change 0 ≤ x ^ (2 * m); rw [pow_mul]; positivity) (likelihood_pos _ _ _).le

theorem momentBound_pos (m : ℕ) (z : ℝ) : 0 < momentBound m z :=
  div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (penalty_pos _)) (half_pos curvature_pos)

theorem even_bound (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (m : ℕ) :
    time d ^ m * evenMoment d a m ≤ momentBound m (tilt d a) ^ m := by
  induction m with
  | zero => simp [even_zero]
  | succ m ih =>
    have h : time d * evenMoment d a (m + 1) ≤
        momentBound m (tilt d a) * evenMoment d a m := by
      rw [momentBound, div_mul_eq_mul_div, le_div_iff₀ (half_pos curvature_pos),
        mul_comm _ (curvature / 2), ← mul_assoc]
      exact even_step hd a m
    have ht := time_pos d
    have hb := momentBound_pos m (tilt d a)
    have hu : momentBound m (tilt d a) ≤ momentBound (m + 1) (tilt d a) := by
      unfold momentBound
      exact div_le_div_of_nonneg_right (add_le_add (by exact_mod_cast
        (show 2*m+1 ≤ 2*(m+1)+1 by omega)) le_rfl) (half_pos curvature_pos).le
    calc
      _ = time d ^ m * (time d * evenMoment d a (m + 1)) := by rw [pow_succ, mul_assoc]
      _ ≤ time d ^ m * (momentBound m (tilt d a) * evenMoment d a m) := by gcongr
      _ = momentBound m (tilt d a) * (time d ^ m * evenMoment d a m) := mul_left_comm _ _ _
      _ ≤ momentBound m (tilt d a) * momentBound m (tilt d a) ^ m :=
        mul_le_mul_of_nonneg_left ih hb.le
      _ ≤ _ := by rw [← pow_succ']; gcongr

theorem scaled_square_le (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) :
    time d * directCost (likelihood d a) ≤ momentBound 1 (tilt d a) := by
  have h := even_bound hd a 1
  rw [pow_one, pow_one] at h
  exact h

end Rati.SLT.DiscountProbe.Local
