/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.TwoRadii

/-! # A sharp oscillation bound and the inverse construction

Every interval [a, b²] strictly above r² can occur as the entire
range of cluster costs at r, using just two reward magnitudes.
For this prior one signal magnitude exhausts the total width bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r s u p q c a b ε : ℝ}
variable {t : ℝ}
open Rati.Learning Rati.Learning.Occupation

variable (hr : 0 < r) (hb : b ∈ Ioc r 1) (ht : t ∈ Ioo (0 : ℝ) 1)
include hr hb ht

theorem twoRadii_upper : costProfile (twoRadii r b t) r 0 = b ^ 2 := by
  have hl := hb.1.trans_eq (twoRadii_radius hr hb ht).symm
  rw [costProfile_middle hr hl, Edge.cost, report_zero,
    twoRadii_outer hr hb ht, twoRadii_value hr hb ht]
  have hb' := hr.trans hb.1
  have ht' := ht.1
  field_simp

theorem twoRadii_lower :
    costProfile (twoRadii r b t) r 1 = zeroCost (twoRadii r b t) := by
  have hl := hb.1.trans_eq (twoRadii_radius hr hb ht).symm
  rw [costProfile_middle hr hl, Edge.cost, report, edge_square, twoRadii_outer hr hb ht,
    twoRadii_value hr hb ht, twoRadii_edge hr hb ht, twoRadii_zero hr hb ht, one_mul,
    one_mul, add_comm (t / b), add_comm (t * b)]
  have he : r ^ 2 * ((1 - t) / r) = (1 - t) * r := by field_simp
  rw [he]

theorem twoRadii_width :
    costWidth (twoRadii r b t) r =
      priorRadius (twoRadii r b t) ^ 2 - zeroCost (twoRadii r b t) := by
  rw [costWidth, twoRadii_lower hr hb ht, twoRadii_upper hr hb ht, twoRadii_radius hr hb ht]

theorem twoRadii_sharp :
    ∑' s : ℝ, costWidth (twoRadii r b t) s =
      priorRadius (twoRadii r b t) ^ 2 - zeroCost (twoRadii r b t) := by
  have hm := twoRadii_mass hr hb ht
  refine le_antisymm (costWidth_total hm) ?_
  rw [← twoRadii_width hr hb ht]
  exact (costWidth_summable hm).le_tsum r (fun x _ => costWidth_nonneg hm x)

theorem twoRadii_rank (c : ℝ) :
    crossingRank (twoRadii r b t) r c =
      (r * (b ^ 2 - c)) / (b * (c - r ^ 2)) * (t / (1 - t)) := by
  rw [crossingRank, twoRadii_value hr hb ht, twoRadii_outer hr hb ht,
    twoRadii_edge hr hb ht]
  have hb' := hr.trans hb.1
  have he : t * b - c * (t / b) = t * (b ^ 2 - c) / b := by
    field_simp
  rw [he]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

def largeRewardMass (r a b : ℝ) :=
  b * (a - r ^ 2) / (b * (a - r ^ 2) + r * (b ^ 2 - a))

omit ht in
theorem largeRewardMass_mem (ha : a ∈ Ioo (r ^ 2) (b ^ 2)) :
    largeRewardMass r a b ∈ Ioo (0 : ℝ) 1 := by
  have hp := mul_pos (hr.trans hb.1) (sub_pos.mpr ha.1)
  have hq := mul_pos hr (sub_pos.mpr ha.2)
  exact ⟨div_pos hp (add_pos hp hq),
    (div_lt_one (add_pos hp hq)).mpr (lt_add_of_pos_right _ hq)⟩

omit ht in
theorem twoRadii_prescribed (ha : a ∈ Ioo (r ^ 2) (b ^ 2)) :
    limitingCosts (twoRadii r b (largeRewardMass r a b)) r = Icc a (b ^ 2) := by
  have hp := largeRewardMass_mem hr hb ha
  rw [limitingCosts_eq, abs_of_pos hr, twoRadii_upper hr hb hp, twoRadii_lower hr hb hp,
    twoRadii_zero hr hb hp]
  have hb' := hr.trans hb.1
  have hd := add_pos (div_pos (sub_pos.mpr hp.2) hr) (div_pos hp.1 hb')
  have ht := add_pos (mul_pos hb' (sub_pos.mpr ha.1)) (mul_pos hr (sub_pos.mpr ha.2))
  congr 1
  rw [div_eq_iff hd.ne', largeRewardMass]
  field_simp
  ring

end Rati.SLT.DiscountProbe.ProbePlan
