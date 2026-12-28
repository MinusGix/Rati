/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionDensityLower
import RatiSLT.InterventionDensityUpper
import RatiSLT.WeightedSlices

/-!
# Sharp frequentist mean posterior cost at zero reward

For each finite intervention design, the fair-data mean has scale
`meanRate`. This can be larger than the order in probability by a
diverging factor. The enlarged quadratic controls the main term. A
uniform exponential moment controls its complement.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open BinaryRegression ShiftedQuadratic MeasureTheory Set

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

theorem zeroRate_le_meanRate : D.zeroRate ≤ 3 * D.meanRate := by
  have hd := D.zeroScale_pos
  have hm := D.meanScale_pos
  have hw := D.width_pos
  change (D.zeroScale * D.width)⁻¹ ≤ 3 * (D.meanScale * D.width)⁻¹
  field_simp
  linarith only [D.meanScale_le]

theorem meanRate_le_inflation : D.meanRate ≤ D.inflation * D.zeroRate := by
  have hd := D.zeroScale_pos
  have hi := D.inflation_pos
  have hm := D.meanScale_pos
  have hw := D.width_pos
  have he : D.zeroScale / D.inflation ≤ D.meanScale := by
    exact (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)).trans
      (minimum_ge D.biasScale_pos.le D.meanBase D.slope)
  change (D.meanScale * D.width)⁻¹ ≤ D.inflation * (D.zeroScale * D.width)⁻¹
  field_simp
  linarith only [(div_le_iff₀ hi).mp he]

private theorem tail_region {w : ℝ × ℝ} (hw : w ∈ square)
    (hk : 2 / tailCoeff * D.inflation ≤ D.energyAt w) :
    w.1 ^ 2 ≤ 2 / tailCoeff * D.zeroRate * Real.exp (tailCoeff * D.energyAt w) := by
  have hc := tailCoeff_pos
  have hd := D.zeroScale_pos
  have hl := D.width_pos
  let u := tailCoeff * D.energyAt w / 2
  have he : D.inflation ≤ u := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at hk
    unfold u
    linarith only [hk]
  have hs : D.width ≤ Real.exp u := by
    have ht := Real.exp_le_exp.mpr he
    rw [D.exp_inflation] at ht
    linarith
  have h : D.zeroScale * w.1 ^ 2 ≤ 2 / tailCoeff * Real.exp u := by
    refine (D.zeroScale_mul (square_mem.mp hw).2).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hm := Real.add_one_le_exp u
    unfold u at hm
    linarith only [hm]
  have hn := mul_le_mul h hs hl.le (by positivity)
  change _ ≤ 2 / tailCoeff * (D.zeroScale * D.width)⁻¹ * _
  rw [show tailCoeff * D.energyAt w = u + u by unfold u; ring, Real.exp_add]
  field_simp at hn ⊢
  linarith only [hn]

theorem expectedCost_lower :
    ∃ l > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Intervention ι),
      l * D.meanRate ≤ D.expectedCost := by
  obtain ⟨c, hc, hlo⟩ := density_lower
  have hk := curvature_pos
  let b := Real.sqrt (curvature / 4) ^ 3 / 12
  have hb : 0 < b := by unfold b; positivity
  refine ⟨c * b / 2, by positivity, fun D => ?_⟩
  have hv := D.volumeScale_pos
  rw [D.expectedCost_eq]
  have h := sublevel_lower D.meanBase_ge D.biasScale_pos.le D.slope
    (show 0 < curvature / 4 by positivity) (by linarith only [curvature_le_half])
    (div_pos hc hv).le D.continuous_density D.density_nonneg (hlo D)
  have he := mul_le_mul_of_nonneg_left D.second_comparison.1 (mul_pos hc hb).le
  refine (le_of_eq ?_).trans (he.trans (le_trans (le_of_eq ?_) h))
  · ring
  · unfold b volumeScale meanScale
    ring

private theorem cutoff_ge : 1 ≤ 2 / tailCoeff := by
  rw [le_div_iff₀ tailCoeff_pos, one_mul, tailCoeff]
  nlinarith only [curvature_le_half, curvature_pos]

variable [DecidableEq ι]

private theorem pointwise_upper {C : ℝ} (hC : 0 < C)
    (hu : ∀ w ∈ square, D.energyAt w ≤ 2 / tailCoeff * D.inflation →
      (1 + D.meanEnergy w) ^ 2 * D.density w ≤ C / D.volumeScale)
    (w : ℝ × ℝ) (hw : w ∈ square) :
    w.1 ^ 2 * D.density w ≤
      C / D.volumeScale * weighted D.meanBase D.biasScale D.slope w +
      2 / tailCoeff * D.zeroRate * (Real.exp (tailCoeff * D.energyAt w) * D.density w) := by
  have hc := tailCoeff_pos
  have hd := D.density_nonneg w
  have hz := D.zeroRate_pos
  have hv := D.volumeScale_pos
  rcases le_total (D.energyAt w) (2 / tailCoeff * D.inflation) with hk | hk
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    have hp := D.meanEnergy_nonneg w
    change _ ≤ _ * (w.1 ^ 2 / (1 + D.meanEnergy w) ^ 2)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (hu w hw hk) (sq_nonneg w.1)]
  · refine le_add_of_nonneg_of_le (by unfold weighted; positivity) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (D.tail_region hw hk) hd

theorem expectedCost_upper :
    ∃ u > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Intervention ι),
      D.expectedCost ≤ u * D.meanRate := by
  obtain ⟨C, hC, hu⟩ := density_upper cutoff_ge
  obtain ⟨V, hV, hv⟩ := density_exp
  have hc := tailCoeff_pos
  refine ⟨C * (Real.pi * 256) * 4 + (2 / tailCoeff) * 3 * V, by positivity, fun D => ?_⟩
  let F := weighted D.meanBase D.biasScale D.slope
  let G (w : ℝ × ℝ) := Real.exp (tailCoeff * D.energyAt w) * D.density w
  have hf : Continuous F := continuous_weighted D.meanBase_ge D.biasScale_pos.le D.slope
  have hg : Continuous G :=
    (continuous_const.mul D.continuous_energy).rexp.mul D.continuous_density
  have h₁ := (hf.continuousOn.integrableOn_compact (μ := volume) compact_square).const_mul
    (C / D.volumeScale)
  have h₂ := (hg.continuousOn.integrableOn_compact (μ := volume) compact_square).const_mul
    (2 / tailCoeff * D.zeroRate)
  have h₃ : Continuous (fun w : ℝ × ℝ => w.1 ^ 2 * D.density w) :=
    (continuous_fst.pow 2).mul D.continuous_density
  have hi := setIntegral_mono_on (h₃.continuousOn.integrableOn_compact compact_square)
    (h₁.add h₂) compact_square.measurableSet (D.pointwise_upper hC (hu D))
  simp only [Pi.add_apply] at hi
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul] at hi
  rw [D.expectedCost_eq, add_mul]
  refine hi.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left
      (weighted_upper D.meanBase_ge D.biasScale_pos.le D.slope)
      (div_pos hC D.volumeScale_pos).le).trans ?_
    have h := mul_le_mul_of_nonneg_left D.second_comparison.2
      (show 0 ≤ C * (Real.pi * 256) by positivity)
    unfold volumeScale
    unfold meanScale at h
    rw [div_eq_mul_inv] at h ⊢
    linarith only [h]
  · have hz := D.zeroRate_pos
    refine (mul_le_mul_of_nonneg_left (hv D) (by positivity)).trans ?_
    have h := mul_le_mul_of_nonneg_left D.zeroRate_le_meanRate
      (show 0 ≤ 2 / tailCoeff * V by positivity)
    linarith only [h]

/-- Two-sided bounds uniform over the finite design, including all
rank deficiencies, boundary shifts and relative speeds of the columns. -/
theorem expectedCost_sharp :
    ∃ l > (0 : ℝ), ∃ u > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Intervention ι),
      l * D.meanRate ≤ D.expectedCost ∧ D.expectedCost ≤ u * D.meanRate := by
  obtain ⟨l, hl, hlo⟩ := expectedCost_lower
  obtain ⟨u, hu, hup⟩ := expectedCost_upper
  exact ⟨l, hl, u, hu, fun D => ⟨hlo D, hup D⟩⟩

end Rati.SLT.DiscountProbe.Intervention
