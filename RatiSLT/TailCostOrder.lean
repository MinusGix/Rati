/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorRadius
import RatiSLT.EdgeCost

/-! # Ordering tail costs at different signal magnitudes

All the additional rewards admitted by lowering a positive threshold
have smaller square than every retained reward. This compares even
the largest cost at the lower threshold with the smallest at the higher.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F G : ℝ → ℝ} {r s p q c : ℝ}

theorem square_integrable (hi : IntegrableOn F unitInterval μ) :
    IntegrableOn (fun x => x ^ 2 * F x) unitInterval μ := by
  have h : ∀ᵐ x ∂μ.restrict unitInterval, ‖x ^ 2‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using square_bound μ
  exact Integrable.bdd_mul hi (by fun_prop) h

theorem priorCost_le_radius (hμ : μ unitInterval ≠ 0)
    (hi : IntegrableOn F unitInterval μ) (hf : ∀ x, 0 ≤ F x)
    (ht : 0 < ∫ x in unitInterval, F x ∂μ) :
    priorCost μ F ≤ priorRadius μ ^ 2 := by
  rw [priorCost, posteriorMean, div_le_iff₀ ht, ← integral_const_mul]
  apply integral_mono_ae (square_integrable hi) (hi.const_mul _)
  filter_upwards [(reward_compact hμ).ae_le continuous_abs] with x hx
  apply mul_le_mul_of_nonneg_right _ (hf x)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) hx 2

/-- The weights agree above the cutoff. Any added mass below
the cutoff can only lower an average at least as high as its square. -/
theorem priorCost_le_of_cut (hi : IntegrableOn F unitInterval μ)
    (hj : IntegrableOn G unitInterval μ)
    (hf : 0 < ∫ x in unitInterval, F x ∂μ) (hg : 0 < ∫ x in unitInterval, G x ∂μ)
    (he : ∀ x, s ≤ |x| → F x = G x) (hle : ∀ x, G x ≤ F x)
    (hs : s ^ 2 ≤ priorCost μ G) : priorCost μ F ≤ priorCost μ G := by
  let a := priorCost μ G
  have ha : (∫ x in unitInterval, x ^ 2 * G x ∂μ) = a * ∫ x in unitInterval, G x ∂μ :=
    (div_mul_cancel₀ _ hg.ne').symm
  have hb : (∫ x in unitInterval, x ^ 2 * F x - a * F x ∂μ) ≤
      ∫ x in unitInterval, x ^ 2 * G x - a * G x ∂μ := by
    refine integral_mono ((square_integrable hi).sub (hi.const_mul a))
      ((square_integrable hj).sub (hj.const_mul a)) fun x => ?_
    dsimp only
    rcases le_or_gt s |x| with hx | hx
    · rw [he x hx]
    rw [← sub_mul, ← sub_mul]
    apply mul_le_mul_of_nonpos_left (hle x)
    apply sub_nonpos.mpr
    rw [← sq_abs x]
    exact (pow_le_pow_left₀ (abs_nonneg x) hx.le 2).trans hs
  rw [integral_sub (square_integrable hi) (hi.const_mul a),
    integral_sub (square_integrable hj) (hj.const_mul a), integral_const_mul,
    integral_const_mul, ha, sub_self, sub_nonpos] at hb
  exact (div_le_iff₀ hf).mpr hb

variable [IsFiniteMeasure μ]

theorem cost_gt_square (hr : 0 < r) (ho : 0 < outerMass μ r) (hp : 0 ≤ p) :
    r ^ 2 < cost μ r p := by
  rw [cost, report, edge_square, lt_div_iff₀ (denominator_pos ho hp)]
  linarith only [outer_gap hr ho]

theorem cost_le_radius (hμ : μ unitInterval ≠ 0) (hr : 0 < r) (ho : 0 < outerMass μ r)
    (hp : p ∈ Icc (0 : ℝ) 1) : cost μ r p ≤ priorRadius μ ^ 2 := by
  rw [← cost_posterior hr]
  exact priorCost_le_radius hμ (integrable μ hr hp) (nonneg hp.1 _)
    (by rw [total μ hr]; exact denominator_pos ho hp.1)

theorem cost_le_inner (hs : 0 < s) (ho : 0 < outerMass μ s)
    (hi : IntegrableOn F unitInterval μ) (hf : ∀ x, 0 ≤ F x)
    (ht : 0 < ∫ x in unitInterval, F x ∂μ)
    (he : ∀ x, s ≤ |x| → F x = reciprocalWeight x) :
    priorCost μ F ≤ cost μ s 1 := by
  rw [← cost_posterior hs]
  have he' (x : ℝ) (hx : s ≤ |x|) : F x = weight s 1 x := by
    rw [he x hx]
    rcases hx.eq_or_lt with h | h
    · rw [eq h.symm, one_mul]
    rw [gt h]
  refine priorCost_le_of_cut hi (integrable μ hs (right_mem_Icc.mpr zero_le_one)) ht
    (by rw [total μ hs]; exact denominator_pos ho zero_le_one) he' (fun x => ?_) ?_
  · rcases le_or_gt s |x| with hx | hx
    · exact (he' _ hx).symm.le
    rw [lt hx]
    exact hf x
  rw [cost_posterior hs]
  exact (cost_gt_square hs ho zero_le_one).le

theorem cost_order (hr : 0 < r) (hrs : r < s) (ho : 0 < outerMass μ s)
    (hor : 0 < outerMass μ r) : cost μ r 0 ≤ cost μ s 1 := by
  rw [← cost_posterior hr]
  exact cost_le_inner (hr.trans hrs) ho (integrable μ hr (left_mem_Icc.mpr zero_le_one))
    (nonneg le_rfl r) (by rw [total μ hr]; exact denominator_pos hor le_rfl)
    (fun _ hx => gt (hrs.trans_le hx) _)

end Rati.SLT.ProductModel.Edge
