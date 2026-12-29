/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EdgeReport

/-! # A boundary atom strictly reduces the posterior square loss

Every reward in the outer component has strictly larger square
than every reward on the edge. Hence a positive mass in both
components gives a nonconstant response, regardless of how
close their supports are.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
  {L K : ℕ → ℝ → ℝ} {n : ℕ}
variable {r p q : ℝ}

def cost (μ : Measure ℝ) (r : ℝ) := report μ r (fun x => x ^ 2)

theorem square_bound (μ : Measure ℝ) :
    ∀ᵐ x ∂μ.restrict unitInterval, |x ^ 2| ≤ 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [abs_of_nonneg (sq_nonneg x)]
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2

theorem edge_square (μ : Measure ℝ) (r : ℝ) :
    edgeValue μ r (fun x => x ^ 2) = r ^ 2 * edgeMass μ r := by
  rw [edgeValue, edgeMass, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  by_cases hx : x ∈ edge r
  · rw [← sq_abs x, show |x| = r from hx]
  rw [edgeWeight, indicator_of_notMem hx, mul_zero, mul_zero]

theorem outer_square (μ : Measure ℝ) (r : ℝ) :
    outerValue μ r (fun x => x ^ 2) = ∫ x in unitInterval ∩ outside r, |x| ∂μ := by
  rw [outerValue, ← setIntegral_indicator (outside_measurable r)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  by_cases hx : x ∈ outside r
  · rw [outerWeight, indicator_of_mem hx, indicator_of_mem hx, reciprocal_square]
  rw [outerWeight, indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

theorem cost_eq (μ : Measure ℝ) (r p : ℝ) :
    cost μ r p = ((∫ x in unitInterval ∩ outside r, |x| ∂μ) + p * (r ^ 2 * edgeMass μ r)) /
      (outerMass μ r + p * edgeMass μ r) := by
  rw [cost, report, outer_square, edge_square]

theorem cost_posterior [IsFiniteMeasure μ] (hr : 0 < r) (p : ℝ) :
    priorCost μ (weight r p) = cost μ r p :=
  report_posterior hr (by fun_prop) (square_bound μ) p

variable [IsFiniteMeasure μ] (hr : 0 < r) (ho : 0 < outerMass μ r)
include hr ho

theorem outer_gap : 0 < outerValue μ r (fun x => x ^ 2) - r ^ 2 * outerMass μ r := by
  have hi := outer_integrable μ hr
  have hh : ∀ᵐ x ∂μ.restrict unitInterval, ‖x ^ 2‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using square_bound μ
  have hj := Integrable.bdd_mul hi (by fun_prop) hh
  let F (x : ℝ) := x ^ 2 * outerWeight r x - r ^ 2 * outerWeight r x
  have hpos (x : ℝ) (hx : x ∈ outside r) : 0 < F x := by
    have he : r < |x| := hx
    have hx' := reciprocal_pos (abs_pos.mp (hr.trans he))
    have hs := pow_lt_pow_left₀ he hr.le (by decide : 2 ≠ 0)
    rw [sq_abs] at hs
    unfold F
    rw [outerWeight, indicator_of_mem hx, ← sub_mul]
    exact mul_pos (sub_pos.mpr hs) hx'
  have hn (x : ℝ) : 0 ≤ F x := by
    by_cases hx : x ∈ outside r
    · exact (hpos x hx).le
    simp [F, outerWeight, hx]
  rw [outerValue, outerMass, ← integral_const_mul, ← integral_sub hj (hi.const_mul _)]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hn)
    (hj.sub (hi.const_mul _))).mpr ?_
  exact (pos_iff_ne_zero.mpr ((outer_pos hr).mp ho)).trans_le
    (measure_mono fun x hx => ⟨(hpos _ hx.1).ne', hx.2⟩)

omit hr ho in
theorem square_det (μ : Measure ℝ) (r : ℝ) :
    determinant μ r (fun x => x ^ 2) =
      -(outerValue μ r (fun x => x ^ 2) - r ^ 2 * outerMass μ r) * edgeMass μ r := by
  rw [determinant, edge_square]
  ring

theorem cost_decreasing (he : 0 < edgeMass μ r) : StrictAntiOn (cost μ r) (Icc 0 1) := by
  apply decreasing ho
  rw [square_det]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (outer_gap hr ho)) he

theorem cost_fixed_iff (c : ℝ) :
    (∀ p ∈ Icc (0 : ℝ) 1, cost μ r p = c) ↔ edgeMass μ r = 0 ∧ cost μ r 0 = c := by
  rw [cost, constant_iff ho, square_det, mul_eq_zero, neg_eq_zero,
    or_iff_right (outer_gap hr ho).ne']

theorem cost_range (c : ℝ) : (∃ p ∈ Icc (0 : ℝ) 1, cost μ r p = c) ↔
    c ∈ Icc (cost μ r 1) (cost μ r 0) := by
  refine ⟨?_, fun hc => intermediate_value_Icc' zero_le_one
    (continuous_report ho (fun x => x ^ 2)) hc⟩
  rintro ⟨p, hp, rfl⟩
  have hh : AntitoneOn (cost μ r) (Icc 0 1) := by
    rcases (edgeMass_nonneg μ r).eq_or_lt with he | he
    · have ht := (cost_fixed_iff hr ho _).mpr ⟨he.symm, rfl⟩
      exact fun _ ha _ hb _ => le_of_eq ((ht _ hb).trans (ht _ ha).symm)
    exact (cost_decreasing hr ho he).antitoneOn
  exact ⟨hh hp (right_mem_Icc.mpr zero_le_one) hp.2, hh (left_mem_Icc.mpr zero_le_one) hp hp.1⟩

end Rati.SLT.ProductModel.Edge
