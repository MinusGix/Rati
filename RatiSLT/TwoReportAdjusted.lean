/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportWeights
import RatiSLT.TwoReportRounding

/-!
# A rounded question at every nonzero relative weight

The construction reuses the rule for a sum, evaluated at a rescaled
mismatch. Its probability of a positive answer has an explicit offset,
signed scale and vanishing calibration error, including at the boundary.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {b z : ℝ} {m : ℕ} {M : ℕ → ℕ} {d : ℕ → ℝ}

theorem GridEnough.rescale (h : GridEnough M d b) (hb : b ≠ 0) :
    Precise M (fun i => d i / |b|) := by
  unfold GridEnough at h
  have hp := h.div_const |b|
  simp only [← min_div_div_right (abs_nonneg b), div_self (abs_ne_zero.mpr hb), mul_div_assoc]
    at hp
  exact hp

namespace Rounding

/-- Apply the existing grid rule at the adjusted mismatch. Reverse
both signs for a negative coefficient. Agreement is unchanged. -/
def adjusted (hm : 0 < m) (b z : ℝ) : Question :=
  if b < 0 then ⟨fun w => ask hm (z / |b|) (fun i => !(w i))⟩ else ask hm (z / |b|)

theorem adjusted_grid (hm : 0 < m) (b z : ℝ) : Grid m (adjusted hm b z) := by
  intro w
  unfold adjusted
  split
  · exact grid hm (z / |b|) (fun i => !(w i))
  exact grid hm (z / |b|) w

theorem adjusted_probability (hb : b ≠ 0) (hm : 0 < m) (hz : 0 < z) (μ : Population) :
    (yes (adjusted hm b z) z μ true - base m (z / |b|)) / (b * scale m (z / |b|)) =
      scaledMoment z 1 μ + b * (factor m (z / |b|) * scaledMoment z 2 μ) := by
  have hr := first_pos hm (z / |b|)
  rw [probability, linked_scaled hz.ne', linked_scaled hz.ne']
  unfold adjusted
  split
  · rename_i h
    rw [abs_of_neg h, div_neg] at hr ⊢
    norm_num [constant, linear, quadratic, ask_true, votes, base, scale, factor]
    field_simp [hr.ne']
    ring
  rename_i h
  rw [abs_of_nonneg (not_lt.mp h)] at hr ⊢
  norm_num [constant, linear, quadratic, ask_true, votes, base, scale, factor]
  field_simp
  ring

theorem adjusted_error (hb : b ≠ 0) (hm : 0 < m) (hz : 0 < z) (μ : Population) :
    |(yes (adjusted hm b z) z μ true - base m (z / |b|)) / (b * scale m (z / |b|)) -
      weightedMoments b μ| ≤
        z ^ 2 + |b| * ((1 - min 1 (m * (z / |b|)) + z / |b|) + 2 * z ^ 2) := by
  have hu : |scaledMoment z 2 μ| ≤ 1 := by
    have hl := linked_bound hz 2 μ
    rw [linked_scaled hz.ne', abs_mul, abs_of_pos (by positivity : 0 < z ^ 2)] at hl
    exact le_of_mul_le_mul_right (hl.trans_eq (one_mul _).symm) (by positivity)
  have hr : 0 < z / |b| := div_pos hz (abs_pos.mpr hb)
  have h : |factor m (z / |b|) * scaledMoment z 2 μ - scaledMoment z 2 μ| ≤
      1 - factor m (z / |b|) := by
    rw [← sub_one_mul, abs_mul, abs_of_nonpos (sub_nonpos.mpr (factor_le hm hr)), neg_sub]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (factor_le hm hr)) hu
  have h₁ := scaled_bias hz 1 μ
  have h₂ := scaled_bias hz 2 μ
  norm_num at h₁ h₂
  rw [adjusted_probability hb hm hz, weightedMoments, add_sub_add_comm, ← mul_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  refine add_le_add h₁ (mul_le_mul_of_nonneg_left
    ((abs_sub_le _ (scaledMoment z 2 μ) _).trans (add_le_add ?_ h₂)) (abs_nonneg b))
  linarith only [h, factor_ge hm hr]

end Rounding

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
