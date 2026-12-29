/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A bound for the cost of protecting a prior atom

Use units of squared resolution. M is squared distance from
the switch to the endpoint, U is the log of one plus the atom
stake divided by the local risk scale s, and B caps the squared
width of an available interval. The slope k depends on the
experiment.
-/

noncomputable section
namespace Rati.SLT.Switch
open Set Real

variable {B M U p s R b d : ℝ}

def excess (B M U k : ℝ) := min B (max 0 (U - k * M))

def envelope (B M U k : ℝ) := min M 1 + excess B M U k

theorem excess_nonneg (hB : 0 ≤ B) (M U k : ℝ) : 0 ≤ excess B M U k :=
  le_min hB (le_max_left _ _)

theorem envelope_nonneg (hB : 0 ≤ B) (hM : 0 ≤ M) (U k : ℝ) :
    0 ≤ envelope B M U k :=
  add_nonneg (le_min hM zero_le_one) (excess_nonneg hB _ _ _)

theorem lower_excess (hB : 0 ≤ B) (hM : 0 ≤ M) (hp : 0 ≤ p) (hs : 0 ≤ s) (hb : 0 < b)
    (he : p = s * (exp U - 1)) (hn : 0 ≤ R)
    (hl : ∀ t ∈ Icc 0 (B / 9), min (p * exp (-(b * (M + t)))) (2 * s * t) ≤ R) :
    s * excess B M U (2 * b) / (2 * b + 9) ≤ R := by
  let E := excess B M U (2 * b)
  have hE : 0 ≤ E := excess_nonneg hB _ _ _
  rcases hE.eq_or_lt with h|h
  · change s * E / _ ≤ R
    rwa [← h, mul_zero, zero_div]
  have hm : E ≤ U - 2 * b * M := by
    have hh : E ≤ max 0 (U - 2 * b * M) := min_le_right _ _
    exact (le_max_iff.mp hh).resolve_left (not_le.mpr h)
  let t := E / (2 * b + 9)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ B / 9 :=
    div_le_div₀ hB (min_le_left _ _) (by norm_num) (by linarith)
  have hx : b * (M + t) ≤ U / 2 := by
    have hh : t * (2 * b + 9) = E := div_mul_cancel₀ _ (by positivity)
    linarith only [hm, hh, ht]
  have h₁ : s * (U / 2) ≤ p * exp (-(b * (M + t))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hx)) hp)
    rw [he, mul_assoc, sub_mul, one_mul, ← exp_add, show U + -(U / 2) = U / 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ hs
    linarith only [add_one_le_exp (U / 2),
      exp_le_one_iff.mpr (show -(U / 2) ≤ 0 by
        have : 0 ≤ b * (M + t) := by positivity
        linarith)]
  rw [mul_div_assoc]
  refine le_trans (le_min ?_ ?_) (hl t ⟨ht, ht'⟩)
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hs) h₁
    change t ≤ U / 2
    have hh : t * (2 * b + 9) = E := div_mul_cancel₀ _ (by positivity)
    nlinarith
  exact le_mul_of_one_le_left (mul_nonneg hs ht) one_le_two |>.trans_eq (by ring)

theorem lower_envelope (hB : 0 ≤ B) (hM : 0 ≤ M) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hb : 0 < b) (he : p = s * (exp U - 1)) (hn : 0 ≤ R)
    (hf : d * s * min M 1 ≤ R)
    (hl : ∀ t ∈ Icc 0 (B / 9), min (p * exp (-(b * (M + t)))) (2 * s * t) ≤ R) :
    (min d (2 * b + 9)⁻¹ / 2) * s * envelope B M U (2 * b) ≤ R := by
  let a := min d (2 * b + 9)⁻¹
  have h₁ : a * s * min M 1 ≤ R := le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hs) (le_min hM zero_le_one)) hf
  have h₂ : a * s * excess B M U (2 * b) ≤ R := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hs) (excess_nonneg hB _ _ _)) ?_
    rw [mul_assoc, ← div_eq_inv_mul]
    exact lower_excess hB hM hp hs hb he hn hl
  change a / 2 * s * (min M 1 + excess B M U (2 * b)) ≤ R
  linarith only [h₁, h₂]

end Rati.SLT.Switch
