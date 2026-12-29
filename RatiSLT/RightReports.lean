/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RightCost
import RatiSLT.PosteriorL1

/-! # Uniform right limits of all boundary reports

For a threshold s just above r, every rank response is close to
the strict tail report at r. The bound is simultaneous over ranks
and all measurable payoffs of absolute value at most one.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c p q ε : ℝ}
variable {g : ℝ → ℝ}

theorem weight_between (hrs : r < s) (hp : p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    outerWeight s x ≤ weight s p x ∧ weight s p x ≤ weight r 0 x := by
  refine ⟨le_add_of_nonneg_right (mul_nonneg hp.1 (on_nonneg _ _)), ?_⟩
  rcases lt_trichotomy |x| s with hx | hx | hx
  · rw [lt hx]
    exact nonneg le_rfl _ _
  · rw [eq hx, gt (hrs.trans_eq hx.symm)]
    exact mul_le_of_le_one_left (reciprocal_nonneg _) hp.2
  rw [gt hx, gt (hrs.trans hx)]

variable [IsFiniteMeasure μ]

theorem report_between (hr : 0 < r) (ho : 0 < outerMass μ r)
    (hp : p ∈ Icc (0 : ℝ) 1) (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict unitInterval, |g x| ≤ 1) :
    report μ r g p ∈ Icc (-1 : ℝ) 1 := by
  have hh := (integral_payoff_bounds (integrable μ hr hp) (ae_of_all _ (nonneg hp.1 _)) hg
    (hb.mono fun _ hx => (abs_le.mp hx : _ ∈ Icc (-1 : ℝ) 1))).2
  have ht : 0 < ∫ x in unitInterval, weight r p x ∂μ := by
    rw [total μ hr]
    exact denominator_pos ho hp.1
  rw [← report_posterior hr hg hb, posteriorMean]
  exact ⟨(le_div_iff₀ ht).mpr hh.1, (div_le_iff₀ ht).mpr hh.2⟩

theorem report_right_bound (hr : 0 < r) (hrs : r < s)
    (ho : 0 < outerMass μ r) (hs : 0 < outerMass μ s) (hp : p ∈ Icc (0 : ℝ) 1)
    (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict unitInterval, |g x| ≤ 1) :
    |report μ s g p - report μ r g 0| ≤
      2 * (outerMass μ r - outerMass μ s) / outerMass μ r := by
  have hi := integrable μ hr (left_mem_Icc.mpr zero_le_one)
  have hj := integrable μ (hr.trans hrs) hp
  have ht : (∫ x in unitInterval, weight r 0 x ∂μ) = outerMass μ r := by
    rw [total μ hr, zero_mul, add_zero]
  have ht' : 0 < ∫ x in unitInterval, weight s p x ∂μ := by
    rw [total μ (hr.trans hrs)]
    exact denominator_pos hs hp.1
  rw [abs_sub_comm, ← report_posterior hr hg hb, ← report_posterior (hr.trans hrs) hg hb]
  apply (posteriorMean_error hi hj (ae_of_all _ (nonneg hp.1 _)) (ht.trans_gt ho) ht' hg hb).trans
  have he : (∫ x in unitInterval, |weight r 0 x - weight s p x| ∂μ) =
      outerMass μ r - (outerMass μ s + p * edgeMass μ s) := by
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (weight_between hrs hp _).2)]
    rw [integral_sub hi hj, ht, total μ (hr.trans hrs)]
  rw [he, ht]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (le_add_of_nonneg_right (mul_nonneg hp.1 (edgeMass_nonneg _ _))) _)
    zero_le_two) ho.le

theorem report_right (hr : 0 < r) (ho : 0 < outerMass μ r) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] r, ∀ p ∈ Icc (0 : ℝ) 1, ∀ g : ℝ → ℝ,
      AEStronglyMeasurable g (μ.restrict unitInterval) →
      (∀ᵐ x ∂μ.restrict unitInterval, |g x| ≤ 1) →
        |report μ s g p - report μ r g 0| < ε := by
  have ht := outerMass_right μ hr
  have hd := (((ht.const_sub (outerMass μ r)).const_mul 2).div_const (outerMass μ r))
  rw [sub_self, mul_zero, zero_div] at hd
  filter_upwards [self_mem_nhdsWithin, ht.eventually (lt_mem_nhds ho),
    hd.eventually (gt_mem_nhds he)] with s hs ho' ht' p hp g hg hb
  exact (report_right_bound hr hs ho ho' hp hg hb).trans_lt ht'

end Rati.SLT.ProductModel.Edge
