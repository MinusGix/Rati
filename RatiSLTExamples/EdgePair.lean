/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardEdge

/-! # A two-point reward prior at the boundary

The outer reward is one. A second, possibly negative, reward x
has prior odds a relative to one. At signal magnitude |x| its
likelihood is only a fraction of its full reciprocal weight.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
  {L K : ℕ → ℝ → ℝ} {n : ℕ}
variable {r p q : ℝ}

def pair (a x : ℝ) := Measure.dirac (1 : ℝ) + ENNReal.ofReal a • Measure.dirac x

instance (a x : ℝ) : IsFiniteMeasure (pair a x) where
  measure_univ_lt_top := by
    rw [pair, add_apply, smul_apply, smul_eq_mul]
    finiteness

variable (ha : 0 ≤ a) (hx : |x| < 1)
include ha hx

theorem pair_integral (f : ℝ → ℝ) :
    (∫ v in unitInterval, f v ∂pair a x) = f 1 + a * f x := by
  have hv : (1 : ℝ) ∈ unitInterval := abs_le.mp (by simp)
  have hu : x ∈ unitInterval := abs_le.mp hx.le
  rw [pair, Measure.restrict_add, Measure.restrict_smul, restrict_dirac,
    restrict_dirac, ite_eq_left hv, ite_eq_left hu, integral_add_measure,
    integral_dirac, integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal ha, smul_eq_mul]
  · exact integrable_dirac (by finiteness)
  exact (integrable_dirac (by finiteness)).smul_measure (ENNReal.ofReal_ne_top)

theorem pair_outer : outerMass (pair a x) |x| = 1 := by
  have hv : (1 : ℝ) ∈ outside |x| := by simpa [outside] using hx
  have hn : x ∉ outside |x| := by simp [outside]
  rw [outerMass, pair_integral ha hx, outerWeight, indicator_of_mem hv, indicator_of_notMem hn]
  simp [reciprocalWeight]

theorem pair_edge : edgeMass (pair a x) |x| = a / |x| := by
  have hv : (1 : ℝ) ∉ edge |x| := by simpa [edge] using hx.ne'
  have hn : x ∈ edge |x| := rfl
  rw [edgeMass, pair_integral ha hx, edgeWeight, indicator_of_notMem hv, indicator_of_mem hn,
    zero_add, reciprocalWeight, div_eq_mul_inv]

theorem pair_outerValue (g : ℝ → ℝ) : outerValue (pair a x) |x| g = g 1 := by
  have hv : (1 : ℝ) ∈ outside |x| := by simpa [outside] using hx
  have hn : x ∉ outside |x| := by simp [outside]
  rw [outerValue, pair_integral ha hx, outerWeight, indicator_of_mem hv, indicator_of_notMem hn]
  simp [reciprocalWeight]

theorem pair_edgeValue (g : ℝ → ℝ) : edgeValue (pair a x) |x| g = a / |x| * g x := by
  have hv : (1 : ℝ) ∉ edge |x| := by simpa [edge] using hx.ne'
  have hn : x ∈ edge |x| := rfl
  rw [edgeValue, pair_integral ha hx, edgeWeight, indicator_of_notMem hv, indicator_of_mem hn,
    reciprocalWeight, div_eq_mul_inv]
  ring

theorem pair_report (g : ℝ → ℝ) (p : ℝ) :
    report (pair a x) |x| g p = (g 1 + p * (a / |x| * g x)) / (1 + p * (a / |x|)) := by
  rw [report, pair_outerValue ha hx, pair_edgeValue ha hx, pair_outer ha hx, pair_edge ha hx]

theorem pair_det (g : ℝ → ℝ) :
    determinant (pair a x) |x| g = a / |x| * (g x - g 1) := by
  rw [determinant, pair_outerValue ha hx, pair_edgeValue ha hx, pair_outer ha hx, pair_edge ha hx]
  ring

omit ha hx in
theorem slice_full (hc : Continuous F) (hp : ∀ v, 0 < F v) :
    sliceWeight F 1 = 1 := by
  have hd := mul_pos zero_lt_two (direct_pos hc hp)
  have he : slice F 1 = 2 * direct F 1 := by
    rw [twice_direct, slice]
    simp only [one_mul]
  rw [sliceWeight, he, inv_mul_cancel₀ hd.ne']

/-- For this prior the response curve is exact at every sample size. -/
theorem pair_exact (hn : x ≠ 0) (hc : Continuous F) (hp : ∀ v, 0 < F v) (g : ℝ → ℝ) :
    posteriorMean (pair a x) unitInterval g (slice F) = report (pair a x) |x| g (radial F |x|) := by
  have ht : x ∈ unitInterval := abs_le.mp hx.le
  rw [← sliceWeight_posterior hc hp, posteriorMean, pair_integral ha hx, pair_integral ha hx,
    slice_full hc hp, sliceWeight_radial F ht hn, reciprocalWeight, pair_report ha hx,
    div_eq_mul_inv a |x|]
  congr 1 <;> ring

omit ha hx in
theorem signed_cut (ha : 0 < a) (hr : r ∈ Ioo (0 : ℝ) 1) :
    report (pair a (-r)) |-r| id a⁻¹ = 0 := by
  have hh : |-r| = r := (abs_neg r).trans (abs_of_pos hr.1)
  rw [pair_report ha.le (hh.trans_lt hr.2), hh, id_eq, id_eq,
    mul_neg, div_mul_cancel₀ _ hr.1.ne', mul_neg, inv_mul_cancel₀ ha.ne', add_neg_cancel, zero_div]

omit ha hx in
theorem signed_decreasing (ha : 0 < a) (hr : r ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (report (pair a (-r)) |-r| id) (Icc 0 1) := by
  have hh : |-r| = r := (abs_neg r).trans (abs_of_pos hr.1)
  have ht := hh.trans_lt hr.2
  apply decreasing (by rw [pair_outer ha.le ht]; norm_num)
  rw [pair_det ha.le ht, hh, id_eq, id_eq]
  exact mul_neg_of_pos_of_neg (div_pos ha hr.1) (by linarith only [hr.1])

end Rati.SLT.ProductModel.Edge
