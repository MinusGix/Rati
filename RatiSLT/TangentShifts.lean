/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TangentBoundary

/-! # The critical power for ordinary disagreement

The normalized direct report and the inverse latent report have
different slopes. Divide each shift by the corresponding slope
to read off the displacement in score units.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {u v r : ℝ}

def shiftConflict (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a u v : ℝ) (i : ℕ) :=
  let t := H.timePath X i ω
  H.conflict X ω i ((1 + a ^ 2 + u / √t) / t) (cappedPrice t (logShift a + v / √t))

def powerConflict (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a r c : ℝ) (i : ℕ) :=
  let t := H.timePath X i ω
  H.conflict X ω i ((1 + a ^ 2) / t) (shiftedPrice r (logShift a) c t)

theorem shift_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (ha : 0 < a) (u v : ℝ) :
    H.shiftConflict X ω a u v =
      H.tangentConflict X ω a (u / (2 * a)) (v / (2 * logSlope a)) := by
  have hp := logSlope_pos ha
  funext i
  simp only [shiftConflict, tangentConflict, directOffer, latentOffer, tangentDirectPrice,
    tangentLatentPrice, directTangent, latentTangent, mul_div_cancel₀ _ (by positivity :
      2 * a ≠ 0), mul_div_cancel₀ _ (by positivity : 2 * logSlope a ≠ 0)]

theorem shift_rule (ha : 0 < a) (u v : ℝ) :
    u / (2 * a) = v / (2 * logSlope a) ↔ logSlope a * u = a * v := by
  have hp := logSlope_pos ha
  rw [div_eq_div_iff (by positivity) (by positivity)]
  constructor <;> intro hh <;> linarith only [hh]

theorem capped_mono (t : ℝ) : Monotone (cappedPrice t) := by
  intro x y h
  exact one_div_le_one_div_of_le (zero_lt_one.trans_le (le_max_left _ _))
    (max_le_max_left _ (sub_le_sub_left h (log t)))

theorem latentOffer_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (ha : 0 < a)
    (c : ℝ) (i : ℕ) : H.latentOffer X ω a (c / (2 * logSlope a)) i =
      cappedPrice (H.timePath X i ω) (logShift a + c / √(H.timePath X i ω)) := by
  have hp := logSlope_pos ha
  rw [latentOffer, tangentLatentPrice, latentTangent, mul_div_cancel₀ _ (by positivity)]

theorem directOffer_zero (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :
    H.directOffer X ω a 0 i = (1 + a ^ 2) / H.timePath X i ω := by
  simp [directOffer, tangentDirectPrice, directTangent]

namespace BoundaryPath
variable (h : H.BoundaryPath X ω a)
include h

theorem shift_iff (u v : ℝ) :
    Tendsto (fraction Occupation.count (H.shiftConflict X ω a u v)) atTop (𝓝 0) ↔
      logSlope a * u = a * v := by
  rw [H.shift_eq X ω h.pos, h.match_iff, shift_rule h.pos]

theorem shift_mismatch (hne : logSlope a * u ≠ a * v) :
    AllFrequencies Occupation.count (H.shiftConflict X ω a u v) := by
  rw [H.shift_eq X ω h.pos]
  exact h.mismatch (mt (shift_rule h.pos u v).mp hne)

theorem power_mismatch (hr : r ≤ 1 / 2) (hc : c ≠ 0) :
    AllFrequencies Occupation.count (H.powerConflict X ω a r c) := by
  have hp := logSlope_pos h.pos
  have ht (i : ℕ) : 1 ≤ H.timePath X i ω := one_le_two.trans (H.time_ge X i ω)
  have hh (i : ℕ) : H.timePath X i ω ^ r ≤ √(H.timePath X i ω) := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (ht i) hr
  unfold powerConflict
  simp only [← H.directOffer_zero X ω]
  rcases hc.lt_or_gt with hn | hn
  · apply h.lower (c := c / (2 * logSlope a)) (div_neg_of_neg_of_pos hn (by positivity))
    filter_upwards with i
    rw [H.latentOffer_eq X ω h.pos]
    have hs := zero_lt_one.trans_le (ht i)
    have hv := div_le_div_of_nonneg_left (neg_nonneg.mpr hn.le)
      (rpow_pos_of_pos hs r) (hh i)
    rw [neg_div, neg_div, neg_le_neg_iff] at hv
    exact capped_mono _ (add_le_add_right hv _)
  apply h.higher (c := c / (2 * logSlope a)) (div_pos hn (by positivity))
  filter_upwards with i
  rw [H.latentOffer_eq X ω h.pos]
  have hs := zero_lt_one.trans_le (ht i)
  exact capped_mono _ (add_le_add_right
    (div_le_div_of_nonneg_left hn.le (by positivity) (hh i)) _)

theorem power_iff (r c : ℝ) :
    Tendsto (fraction Occupation.count (H.powerConflict X ω a r c)) atTop (𝓝 0) ↔
      c = 0 ∨ 1 / 2 < r := by
  constructor
  · intro hh
    by_contra! hn
    exact (h.power_mismatch hn.2 hn.1).not_tendsto 0 hh
  rintro (rfl | hr)
  · have he : H.powerConflict X ω a r 0 = H.shiftConflict X ω a 0 0 := by
      funext i
      simp [powerConflict, shiftConflict, shiftedPrice]
    rw [he, h.shift_iff]
    simp
  exact h.toHarmonicPath.shifted_match h.pos hr c

end BoundaryPath
end Rati.SLT.DiscountProbe.ProbePlan
