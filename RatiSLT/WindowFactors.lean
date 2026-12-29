/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogRootLimit
import RatiSLT.TransitionWidth

/-! # Separating the factors of the prior odds in the price window

The design multiplier after removing square root exposure
is comparable to the square root of log exposure. Its logarithm
is negligible compared to this scale.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {a b c B J k L K u v x y : ℝ}

def designFactor (B J c : ℝ) := J / ((1 + c) * √B)

theorem window_factors (hb : 1 < B) (ha : 0 < a) (hu : 0 < b)
    (hc : 1 ≤ c) (hw : c ∈ Icc (a * windowScale B) (b * windowScale B))
    (hl : 4 * B ≤ J) (hj : J ≤ L * B) :
    designFactor B J c ∈ Icc (2 / b * √(log B)) (L / a * √(log B)) ∧
    √J / (1 + c) ∈ Icc (1 / b * √(log B)) (√L / a * √(log B)) := by
  have hn := zero_lt_one.trans hb
  have h₁ := log_pos hb
  have h₂ := zero_lt_one.trans_le hc
  have h₃ := (windowScale_pos hb)
  have h₄ : 1 + c ≤ 2 * b * windowScale B := by linarith only [hw.2, hc]
  have h₅ := hw.1.trans (le_add_of_nonneg_left zero_le_one : c ≤ 1 + c)
  have hh : 2 * √B ≤ √J := le_sqrt_of_sq_le (by rw [mul_pow, sq_sqrt hn.le]; norm_num; exact hl)
  have hg : √J ≤ √L * √B := by rw [← sqrt_mul' _ hn.le]; exact sqrt_le_sqrt hj
  have he := mul_self_sqrt hn.le
  unfold designFactor
  have hk : 0 ≤ L := nonneg_of_mul_nonneg_left
    ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn.le).trans (hl.trans hj)) hn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (div_le_div₀ ((by positivity : 0 ≤ 4 * B).trans hl) hl
      (by positivity)
      (show (1 + c) * √B ≤ 2 * b * windowScale B * √B by gcongr))
    rw [windowScale]
    field_simp
    nlinarith only [he]
  · refine (div_le_div₀ (by positivity) hj (by positivity)
      (show a * windowScale B * √B ≤ (1 + c) * √B by gcongr)).trans ?_
    rw [windowScale]
    field_simp
    nlinarith only [congrArg (L * ·) he]
  · refine le_trans ?_ (div_le_div₀ (by positivity) hh (by positivity) h₄)
    rw [windowScale]
    field_simp
    exact le_rfl
  refine (div_le_div₀ (by positivity) hg (by positivity) h₅).trans ?_
  rw [windowScale]
  field_simp
  exact le_rfl

theorem price_shift_error (hb : 1 < B) (ha : 0 < a)
    (hw : a * windowScale B ≤ c) (hj : J ≤ L * B) :
    √J / c - √J / (1 + c) ∈ Icc 0 (√L / a ^ 2 * (widthPrice B)⁻¹) := by
  have hn := zero_lt_one.trans hb
  have hl := log_pos hb
  have hr := windowScale_pos hb
  have hp := (mul_pos ha hr).trans_le hw
  have hg : √J ≤ √L * √B := by rw [← sqrt_mul' _ hn.le]; exact sqrt_le_sqrt hj
  refine ⟨sub_nonneg.mpr (div_le_div_of_nonneg_left (sqrt_nonneg _) hp
    (le_add_of_nonneg_left zero_le_one)), ?_⟩
  rw [show √J / c - √J / (1 + c) = √J / (c * (1 + c)) by field_simp; ring]
  refine le_trans (div_le_div₀ (by positivity) hg (by positivity)
    (show (a * windowScale B) ^ 2 ≤ c * (1 + c) by
      rw [sq]; exact mul_le_mul hw (hw.trans (by linarith)) (by positivity) hp.le)) ?_
  rw [widthPrice, windowScale, mul_pow, div_pow, sq_sqrt hn.le, sq_sqrt hl.le]
  field_simp
  rw [sq_sqrt hn.le]

end Rati.SLT.Switch
