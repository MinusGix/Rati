/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FrequencyProfile

/-! # An exact Bayes risk profile including unbounded displacements

The remainder in twice the loss is little-o of one plus
the gap. In particular the estimate has additive precision
when the gap stays bounded.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {G m w U b : ℕ → ℝ} {K M d r s L : ℝ}
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, unitInterval → ProbDist (A n) ℝ}
    {Z : ∀ n, A n → ℝ} {f : ∀ n, A n → Bool}

def profileRemainder (R b : ℝ) := (2 * R - (1 + b ^ 2)) / (1 + b)

theorem profile_estimate {R S x y b : ℝ} (hb : 0 ≤ b)
    (h₁ : S + b ^ 2 / 2 + b * x ≤ R) (h₂ : R ≤ S + b ^ 2 / 2 + b * y) :
    |profileRemainder R b| ≤ 2 * (|S - 1 / 2| + |x| + |y|) := by
  rw [profileRemainder, abs_div, abs_of_pos (by positivity : 0 < 1 + b),
    div_le_iff₀ (by positivity), abs_le]
  have hs := mul_nonneg hb (abs_nonneg (S - 1 / 2))
  have hx := mul_nonneg hb (abs_nonneg x)
  have hy := mul_nonneg hb (abs_nonneg y)
  constructor
  · linarith only [h₁, hs, hy, abs_nonneg x, abs_nonneg y, neg_le_abs (S - 1 / 2),
      mul_le_mul_of_nonneg_left (neg_le_abs x) hb]
  linarith only [h₂, hs, hx, abs_nonneg x, abs_nonneg y, le_abs_self (S - 1 / 2),
    mul_le_mul_of_nonneg_left (le_abs_self y) hb]

theorem ScoredFamily.profile (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hf : ∀ᶠ n in atTop, ProfileAt (P n) (f n) (G n) (w n) (U n) (m n)) :
    Tendsto (fun n => profileRemainder (loss (P n) (f n) (G n ^ 2) (U n) (w n))
      (m n - G n * w n)) atTop (𝓝 0) := by
  obtain ⟨hs, hy⟩ := h.reference hm hf
  have hx := h.frequency_limit hm hf
  have ht := ((((hs.sub_const (1 / 2)).abs.add hx.abs).add hy.abs).const_mul 2)
  simp only [sub_self, abs_zero, add_zero, mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hf, h.wide hm] with n hn hw
  rw [Real.norm_eq_abs]
  obtain ⟨h₁, h₂⟩ := hn.comparison hw.continuous hw.scale hw.center_mem
  exact profile_estimate (sub_nonneg.mpr hn.gap) h₁ h₂

theorem profile_ratio_bound {R b : ℝ} (hb : 0 ≤ b) :
    |2 * R / (1 + b ^ 2) - 1| ≤ 2 * |profileRemainder R b| := by
  have hn : 0 < 1 + b ^ 2 := by positivity
  have he : 2 * R / (1 + b ^ 2) - 1 =
      profileRemainder R b * ((1 + b) / (1 + b ^ 2)) := by
    unfold profileRemainder
    field_simp
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < (1 + b) / (1 + b ^ 2)), mul_comm]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn).mpr
    (by nlinarith [sq_nonneg (b - 1)])) (abs_nonneg _)

theorem ScoredFamily.ratio (h : ScoredFamily P Z K G) (hm : CubicRange G m)
    (hf : ∀ᶠ n in atTop, ProfileAt (P n) (f n) (G n) (w n) (U n) (m n)) :
    Tendsto (fun n => 2 * loss (P n) (f n) (G n ^ 2) (U n) (w n) /
      (1 + (m n - G n * w n) ^ 2)) atTop (𝓝 1) := by
  have ht := (h.profile hm hf).abs.const_mul 2
  rw [abs_zero, mul_zero] at ht
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (hf.mono fun n hn => ?_) ht)
  rw [Real.norm_eq_abs]
  exact profile_ratio_bound (sub_nonneg.mpr hn.gap)

end Rati.SLT.Switch
