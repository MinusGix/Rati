/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InteriorAverage

/-! # An effective cutoff and sharp loss for the optimal rule

A single constant controls the average disagreement with
a noiseless threshold and the error in recovering its
displacement from the square root of the loss.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

def actionConstant (k L : ℝ) := ruleConstant k + 2 * leftConstant k L

theorem actionConstant_pos (k L : ℝ) : 0 < actionConstant k L :=
  add_pos_of_nonneg_of_pos (sqrt_nonneg _) (mul_pos zero_lt_two (leftConstant_pos _ _))

theorem Geometry.optimal_disagreement (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    √B * disagreement P f (max x.val w) ≤ actionConstant k L := by
  have hh := h.frequency_upper hf hb hk hu hx he hw hw'
  rw [frequency_errors h.continuous] at hh
  unfold actionConstant disagreement
  linarith only [hh, h.left_average hf hb hk hl hu hx he hw hw']

theorem Geometry.optimal_root (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    |√(2 * loss P f B U w) - √B * (max x.val w - w)| ≤ actionConstant k L := by
  have hr := rightError_nonneg P f (max_le (hx.half.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
    (hw'.trans (by norm_num)))
  have hs : 0 ≤ ruleConstant k := sqrt_nonneg _
  have ha := (leftConstant_pos k L).le
  have hr' : √B * (frequency P f - w) ≤ √(2 * loss P f B U w) :=
    le_sqrt_of_sq_le (scaled_frequency h.continuous f ⟨hw.le, by linarith⟩ hb.le hu)
  have hz := frequency_errors h.continuous f (max x.val w)
  have ht : 0 ≤ √B * (max x.val w - w) + ruleConstant k :=
    add_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (le_max_right _ _))) hs
  rw [abs_le, actionConstant]
  constructor
  · linarith only [hs, ha, hr', congrArg (√B * ·) hz, mul_nonneg (sqrt_nonneg B) hr,
      h.left_average hf hb hk hl hu hx he hw hw']
  linarith only [ha, sqrt_le_iff.mpr ⟨ht, h.optimal_upper hf hb hk hu hx he hw hw'⟩]

end Rati.SLT.Switch
