/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadiusRule

/-! # A uniform upper bound using the information radius

Use a constant action when the radius reaches its cap or the
profile falls below one. Otherwise the likelihood test gives
a matching upper bound across the transition.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U w : ℝ} {x : unitInterval}

def upperFactor (k L : ℝ) := max 36 (max (2 + 4 / k) (2 * L * exp (2 * L) + 1))

theorem upperFactor_pos (k L : ℝ) : 0 < upperFactor k L :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 36) (le_max_left _ _)

theorem Geometry.radius_upper (h : Geometry P B k L)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U)
    (hx : AtRadius P U x) (hw : 0 < w) (hw' : w ≤ 1 / 3) :
    ∃ f, loss P f B U w ≤ upperFactor k L * profile B w x.val := by
  let H := profile B w x.val
  have hn : 0 ≤ H := profile_nonneg hb.le _ _
  have he : B * max (x.val - w) 0 ^ 2 ≤ H :=
    le_add_of_nonneg_left (le_min (by positivity) zero_le_one)
  rcases hx.exact_or_cap with hU|hU
  · rcases le_or_gt 1 H with ha|ha
    · obtain ⟨f, hf⟩ := h.radius_rule hb hk hx hU hw (by linarith)
      have h₁ : 2 + 4 / k ≤ upperFactor k L := le_max_of_le_right (le_max_left _ _)
      refine ⟨f, hf.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hn))⟩
      linarith only [he, le_mul_of_one_le_right (by positivity : 0 ≤ 1 + 4 / k) ha]
    have h₁ : 2 * L * exp (2 * L) + 1 ≤ upperFactor k L :=
      le_max_of_le_right (le_max_right _ _)
    have h₂ : B * w ^ 2 ≤ 1 := by
      by_contra! hm
      unfold H profile at ha
      rw [min_eq_right hm.le] at ha
      linarith only [ha, mul_nonneg hb.le (sq_nonneg (max (x.val - w) 0))]
    have hH : H = B * w ^ 2 + B * max (x.val - w) 0 ^ 2 := by
      unfold H profile
      rw [min_eq_left h₂]
    have hh : U ≤ 2 * L * H := by
      rw [← hU, hH]
      refine (h.bounds hx.half).2.trans ?_
      linarith only [mul_le_mul_of_nonneg_left
        (radius_scale (w := w) hb.le x.property.1) hl.le]
    have ht : exp U - 1 ≤ exp (2 * L) * (2 * L * H) := by
      have h₃ := mul_le_mul_of_nonneg_left (add_one_le_exp (-U)) (exp_pos U).le
      rw [← exp_add, add_neg_cancel, exp_zero] at h₃
      refine le_trans ?_ (mul_le_mul (exp_le_exp.mpr
        (hh.trans (mul_le_of_le_one_right (by positivity) ha.le))) hh hu (exp_pos _).le)
      linarith only [h₃]
    refine ⟨fun _ => false, le_trans ?_ (mul_le_mul_of_nonneg_right h₁ hn)⟩
    rw [loss_safe _ _ _ ⟨hw.le, by linarith⟩]
    linarith only [ht, hH, mul_nonneg hb.le (sq_nonneg (max (x.val - w) 0)), hn]
  refine ⟨fun _ => true, (h.loss_left U hb.le hw.le).trans ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  have hq : (1 / 6 : ℝ) ≤ max (x.val - w) 0 :=
    le_max_of_le_left (by linarith only [hU, hw'])
  linarith only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) hq 2) hb.le, he]

end Rati.SLT.Switch
