/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SwitchEnvelope

/-! # Choosing the shift for a given prior

For a small atom, the safe action alone suffices near the
endpoint. For a very large atom, the opposite action suffices.
Between these cases, shift just far enough to reduce the miss
term to the local risk scale.
-/

noncomputable section
namespace Rati.SLT.Switch
open Set Real

variable {B M U p s R b : ℝ}

def ceiling (b : ℝ) := 4 + 36 / b + 4 * exp (1 + b) * (1 + b)

theorem ceiling_pos (hb : 0 < b) : 0 < ceiling b := by unfold ceiling; positivity

theorem upper_envelope (hB : 0 ≤ B) (hM : 0 ≤ M) (hU : 0 ≤ U) (hs : 0 ≤ s)
    (hb : 0 < b) (he : p = s * (exp U - 1))
    (hl : R ≤ 4 * p + 2 * s * M) (hr : R ≤ 4 * s * B)
    (hu : ∀ t ∈ Icc 0 (B / 9), R ≤ 4 * p * exp (-(b * (M + t))) +
      4 * s * (2 / b + t)) :
    R ≤ ceiling b * s * envelope B M U b := by
  let E := excess B M U b
  let H := envelope B M U b
  have hE : 0 ≤ E := excess_nonneg hB _ _ _
  have hH : 0 ≤ H := envelope_nonneg hB hM _ _
  have hm : E ≤ H := le_add_of_nonneg_left (le_min hM zero_le_one)
  have h₀ : 4 + 36 / b ≤ ceiling b := le_add_of_nonneg_right (by positivity)
  have h₁ : 0 ≤ 36 / b := by positivity
  have h₂ : 4 ≤ ceiling b := le_trans (le_add_of_nonneg_right h₁) h₀
  rcases le_or_gt B E with h|h
  · exact hr.trans (mul_le_mul (mul_le_mul_of_nonneg_right h₂ hs) (h.trans hm) hB
      (mul_nonneg (ceiling_pos hb).le hs))
  have h₃ : U ≤ b * M + E := by
    have hh : E = max 0 (U - b * M) := min_eq_right ((min_lt_iff.mp h).resolve_left
      (lt_irrefl _)).le
    linarith only [hh, le_max_right 0 (U - b * M)]
  rcases le_or_gt (B / 9) (E / b) with h'|h'
  · refine hr.trans ?_
    rw [mul_comm 4 s, mul_assoc, mul_comm (ceiling b), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hs
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)).trans h₀) hH)
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith only [h', div_le_div_of_nonneg_right hm hb.le]
  rcases le_or_gt 1 H with h₄|h₄
  · have hx : p * exp (-(b * (M + E / b))) ≤ s := by
      rw [he, mul_assoc]
      refine mul_le_of_le_one_right hs ?_
      have ht : U ≤ b * (M + E / b) := by
        rw [mul_add, mul_div_cancel₀ _ hb.ne']
        exact h₃
      refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ one_pos.le)
        (exp_pos _).le) ?_
      rw [← exp_add, exp_le_one_iff]
      linarith only [ht]
    refine (hu (E / b) ⟨div_nonneg hE hb.le, h'.le⟩).trans ?_
    have hy := mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 4)
    have ht : 2 / b + E / b ≤ 3 / b * H := by
      rw [← add_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith only [hm, h₄]) hb.le
    have hq := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4 * s)
    have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hs) hH
    change _ ≤ ceiling b * s * H
    simp only [div_eq_mul_inv] at hq hc hy h₁ ⊢
    linarith only [hy, hq, hc, le_mul_of_one_le_right hs h₄,
      mul_nonneg (mul_nonneg h₁ hs) hH]
  have h₅ : M ≤ 1 := by
    by_contra! hm'
    have hh : H = 1 + E := by unfold H envelope; rw [min_eq_right hm'.le]
    linarith
  have hh : H = M + E := by unfold H envelope; rw [min_eq_left h₅]
  have hx : U ≤ (1 + b) * H := by
    rw [hh]
    linarith only [h₃, mul_nonneg hb.le hE, hM]
  have hy : exp U - 1 ≤ exp (1 + b) * ((1 + b) * H) := by
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (-U)) (exp_pos U).le
    rw [← exp_add, add_neg_cancel, exp_zero] at ht
    refine le_trans ?_ (mul_le_mul (exp_le_exp.mpr (hx.trans
      (mul_le_of_le_one_right (by positivity) h₄.le))) hx hU (exp_pos _).le)
    linarith only [ht]
  refine hl.trans ?_
  rw [he]
  change _ ≤ ceiling b * s * H
  unfold ceiling
  linarith only [mul_le_mul_of_nonneg_left hy hs,
    mul_nonneg (mul_nonneg h₁ hs) hH,
    mul_le_mul_of_nonneg_left (show M ≤ H by linarith only [hh, hE]) hs, mul_nonneg hs hH]

end Rati.SLT.Switch
