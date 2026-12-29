/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadiusFloor

/-! # A lower bound using the information radius

The first term is a local testing cost at the decision switch.
The second depends on how far past that switch the endpoint
remains difficult to reject, in units of a squared resolution.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w : ℝ} {x : unitInterval}
variable {d : ℝ}

def profile (B w t : ℝ) := min (B * w ^ 2) 1 + B * max (t - w) 0 ^ 2

theorem profile_nonneg (hb : 0 ≤ B) (w t : ℝ) : 0 ≤ profile B w t :=
  add_nonneg (le_min (mul_nonneg hb (sq_nonneg w)) zero_le_one) (mul_nonneg hb (sq_nonneg _))

theorem profile_pos (hb : 0 < B) (hw : 0 < w) (t : ℝ) : 0 < profile B w t :=
  add_pos_of_pos_of_nonneg (lt_min (by positivity) one_pos) (mul_nonneg hb.le (sq_nonneg _))

theorem radius_scale (hb : 0 ≤ B) (ht : 0 ≤ t) :
    B * t ^ 2 ≤ 2 * (B * w ^ 2 + B * max (t - w) 0 ^ 2) := by
  rcases le_total t w with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h 2) hb,
      mul_nonneg hb (sq_nonneg w)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  linarith only [mul_nonneg hb (sq_nonneg (t - 2 * w))]

def lowerFactor (k L d : ℝ) :=
  let K := 64 * L / k ^ 2
  min d (min (d / K) (min (min (k / 16) (1 / 32))
    (min (k * exp (-(3 * (2 * L * (1 + K)) + 2)) / 4) (1 / 32)))) / 2

theorem lowerFactor_pos (hk : 0 < k) (hl : 0 < L) (hd : 0 < d) :
    0 < lowerFactor k L d := by
  unfold lowerFactor
  dsimp only
  positivity

theorem Geometry.radius_lower (h : Geometry P B k L) (f : A → Bool)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hd : 0 < d) (hu : 0 ≤ U)
    (hx : AtRadius P U x) (hw : 0 ≤ w)
    (hf : d * min (B * w ^ 2) 1 ≤ loss P f B U w) :
    lowerFactor k L d * profile B w x.val ≤ loss P f B U w := by
  let K := 64 * L / k ^ 2
  let a := min (k / 16) (1 / 32)
  let b := min (k * exp (-(3 * (2 * L * (1 + K)) + 2)) / 4) (1 / 32)
  let m := min d (min (d / K) (min a b))
  have hK : 0 < K := by unfold K; positivity
  have hm : 0 < m := by unfold m a b; positivity
  have h₁ : m * min (B * w ^ 2) 1 ≤ loss P f B U w :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (le_min (mul_nonneg hb.le (sq_nonneg _)) zero_le_one)).trans hf
  have h₂ : m * (B * max (x.val - w) 0 ^ 2) ≤ loss P f B U w := by
    rcases le_or_gt x.val w with ht|ht
    · rw [max_eq_right (sub_nonpos.mpr ht), zero_pow (by decide), mul_zero, mul_zero]
      exact (mul_nonneg hm.le (le_min (by positivity) zero_le_one)).trans h₁
    rw [max_eq_left (sub_nonneg.mpr ht.le)]
    have hn := mul_nonneg hb.le (sq_nonneg (x.val - w))
    have h₀ : m ≤ min (d / K) (min a b) := min_le_right _ _
    rcases le_total K (B * (x.val - w) ^ 2) with he|he
    · exact (mul_le_mul_of_nonneg_right (h₀.trans (min_le_of_right_le (min_le_left _ _))) hn).trans
        (h.wide f hb hk hl hu hx hw ht he)
    rcases le_total 1 (B * w ^ 2) with hv|hv
    · rw [min_eq_right hv, mul_one] at hf
      exact (mul_le_mul_of_nonneg_left he hm.le).trans
        (((le_div_iff₀ hK).mp (h₀.trans (min_le_left _ _))).trans hf)
    have hh := radius_scale (t := x.val) (w := w) hb.le x.property.1
    rw [max_eq_left (sub_nonneg.mpr ht.le)] at hh
    have hp : L * B * x.val ^ 2 ≤ 2 * L * (1 + K) := by
      rw [mul_assoc, mul_comm 2 L, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hh.trans
        (mul_le_mul_of_nonneg_left (add_le_add hv he) zero_le_two)) hl.le
    exact (mul_le_mul_of_nonneg_right (h₀.trans (min_le_of_right_le (min_le_right _ _))) hn).trans
      (h.short f hb hk hl hu hx hw ht hp)
  change m / 2 * (min (B * w ^ 2) 1 + B * max (x.val - w) 0 ^ 2) ≤ _
  linarith only [h₁, h₂]

end Rati.SLT.Switch
