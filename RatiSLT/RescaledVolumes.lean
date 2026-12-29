/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LossWeight

/-! # Sublevel and Laplace bounds at a freely chosen scale

In a test that costs a constant depending on the tilt, the
tilt can still be made arbitrarily large before sending the
sample size to infinity. Preserve the power of that constant.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory MeasureTheory Filter Set Asymptotics
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {K : W → ℝ} {l m c : ℝ}

theorem laplaceScale_dilation (l m : ℝ) (hc : 0 < c) :
    Tendsto (fun t => laplaceScale l m (c * t) / laplaceScale l m t)
      atTop (𝓝 (c ^ (-l))) := by
  refine ((tendsto_llcScale_div_const_ratio (lam := l) (theta := m) hc).comp
    tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [laplaceScale_eq_llcScale_inv ht, laplaceScale_eq_llcScale_inv (mul_pos hc ht)]
  simp only [Function.comp_apply, mul_inv_rev, div_eq_mul_inv]

theorem rescaled_volume_lower (hv : HasLLCExponentsOn μ univ K l m) (hc : 0 < c) :
    ∃ b > (0 : ℝ), ∀ᶠ t in atTop, b * laplaceScale l m t ≤
      μ.real {w | K w ≤ (c * t)⁻¹} := by
  obtain ⟨A, hA, hh⟩ := hv.2.exists_pos
  have ht := (tendsto_id.const_mul_atTop hc)
  have hp := Real.rpow_pos_of_pos hc (-l)
  refine ⟨(c ^ (-l) / 2) / A, by positivity, ?_⟩
  filter_upwards [(tendsto_inv_atTop_nhdsGT_zero.comp ht).eventually hh.bound,
    (laplaceScale_dilation l m hc).eventually (lt_mem_nhds (half_lt_self hp)),
    eventually_gt_atTop 1, ht.eventually (eventually_gt_atTop 1)] with t h h' h₁ h₂
  change 1 < c * t at h₂
  change ‖llcScale l m (c * t)⁻¹‖ ≤ A * ‖sublevelVol μ univ K (c * t)⁻¹‖ at h
  rw [← laplaceScale_eq_llcScale_inv (zero_lt_one.trans h₂),
    Real.norm_of_nonneg (laplaceScale_pos h₂).le,
    Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _), sublevelVol, univ_inter] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hA, mul_comm _ A]
  exact ((lt_div_iff₀ (laplaceScale_pos h₁)).mp h').le.trans h

theorem rescaled_laplace_upper (hv : HasLLCExponentsOn μ univ K l m) (hl : 0 < l)
    (hf : μ univ ≠ ∞) (hm : Measurable K) (hn : ∀ w, 0 ≤ K w)
    {b : ℝ} (hb : 0 < b) :
    ∃ c > (0 : ℝ), ∀ᶠ t in atTop,
      laplaceIntegral μ univ K (c * t) ≤ b * laplaceScale l m t := by
  obtain ⟨A, hA, hh⟩ :=
    (hv.laplace_isTheta hm.aemeasurable (.of_forall hn) hf).1.exists_pos
  obtain ⟨c, hc, hs⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_rpow_neg_atTop hl).eventually (gt_mem_nhds (div_pos hb hA)))).exists
  have ht := tendsto_id.const_mul_atTop hc
  refine ⟨c, hc, ?_⟩
  filter_upwards [ht.eventually hh.bound,
    (laplaceScale_dilation l m hc).eventually (gt_mem_nhds hs),
    eventually_gt_atTop 1, ht.eventually (eventually_gt_atTop 1)] with t h h' h₁ h₂
  change 1 < c * t at h₂
  change ‖laplaceIntegral μ univ K (c * t)‖ ≤ A * ‖laplaceScale l m (c * t)‖ at h
  rw [Real.norm_of_nonneg (laplaceScale_pos h₂).le, Real.norm_eq_abs] at h
  refine ((le_abs_self _).trans h).trans ?_
  rw [div_lt_div_iff₀ (laplaceScale_pos h₁) hA, mul_comm _ A] at h'
  exact h'.le

end Rati.SLT
