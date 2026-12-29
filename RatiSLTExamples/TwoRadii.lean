/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CrossingFrequency
import RatiSLT.PriorContamination

/-! # A probability prior on two positive reward magnitudes

The smaller atom is exactly at the true signal. Write t for
the probability of the larger reward b.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r s u p q c a b ε : ℝ}
variable {t : ℝ}
open Rati.Learning Rati.Learning.Occupation

def twoRadii (r b t : ℝ) := contaminate t (Measure.dirac r) (Measure.dirac b)

instance (r b t : ℝ) : IsFiniteMeasure (twoRadii r b t) where
  measure_univ_lt_top := by
    rw [twoRadii, contaminate_apply]
    finiteness

theorem twoRadii_prob (r b : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (twoRadii r b t) :=
  contaminate_probability (Ioo_subset_Icc_self ht) _ _

theorem twoRadii_distance (r b : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (S : Set ℝ) :
    |(twoRadii r b t).real S - (Measure.dirac r).real S| ≤ t :=
  contaminate_distance (Ioo_subset_Icc_self ht) _ _ S

variable (hr : 0 < r) (hb : b ∈ Ioc r 1) (ht : t ∈ Ioo (0 : ℝ) 1)
include hr hb ht

theorem twoRadii_integral (f : ℝ → ℝ) :
    (∫ x in ProductModel.unitInterval, f x ∂twoRadii r b t) =
      (1 - t) * f r + t * f b := by
  have hm : r ∈ ProductModel.unitInterval := ⟨by linarith only [hr], hb.1.le.trans hb.2⟩
  have hn : b ∈ ProductModel.unitInterval := ⟨hm.1.trans hb.1.le, hb.2⟩
  rw [twoRadii, contaminate, Measure.restrict_add, Measure.restrict_smul,
    Measure.restrict_smul, restrict_dirac, restrict_dirac, ite_eq_left hm, ite_eq_left hn,
    integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2.le),
    ENNReal.toReal_ofReal ht.1.le]
  all_goals exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

theorem twoRadii_mass : twoRadii r b t ProductModel.unitInterval ≠ 0 := by
  intro hz
  have he := twoRadii_integral hr hb ht (fun _ => 1)
  simp [measureReal_def, hz] at he

theorem twoRadii_radius : priorRadius (twoRadii r b t) = b := by
  have h (s : ℝ) : s < priorRadius (twoRadii r b t) ↔ s < b := by
    have hm : r ∈ ProductModel.unitInterval := ⟨by linarith only [hr], hb.1.le.trans hb.2⟩
    have hn : b ∈ ProductModel.unitInterval := ⟨hm.1.trans hb.1.le, hb.2⟩
    rw [lt_priorRadius (twoRadii_mass hr hb ht), twoRadii, ne_eq, contaminate_zero ht]
    by_cases hsb : s < b
    · simp [outside, hn, abs_of_pos (hr.trans hb.1), hsb]
    have hsr : ¬s < r := fun hsr => hsb (hsr.trans hb.1)
    simp [outside, hm, hn, abs_of_pos hr, abs_of_pos (hr.trans hb.1), hsb, hsr]
  exact le_antisymm (le_of_not_gt fun hh => ((h _).mp hh).false)
    (le_of_not_gt fun hh => ((h _).mpr hh).false)

theorem twoRadii_outer : outerMass (twoRadii r b t) r = t / b := by
  rw [outerMass, twoRadii_integral hr hb ht, outerWeight,
    indicator_of_notMem (show r ∉ outside r by simp [outside, abs_of_pos hr]),
    indicator_of_mem (show b ∈ outside r by
      simpa only [outside, mem_ofPred_eq, abs_of_pos (hr.trans hb.1)] using hb.1)]
  rw [mul_zero, zero_add, reciprocalWeight, abs_of_pos (hr.trans hb.1), div_eq_mul_inv]

theorem twoRadii_edge : edgeMass (twoRadii r b t) r = (1 - t) / r := by
  rw [edgeMass, twoRadii_integral hr hb ht, edgeWeight,
    indicator_of_mem (show r ∈ edge r from abs_of_pos hr),
    indicator_of_notMem (show b ∉ edge r by
      simpa only [edge, mem_ofPred_eq, abs_of_pos (hr.trans hb.1)] using hb.1.ne')]
  rw [mul_zero, add_zero, reciprocalWeight, abs_of_pos hr, div_eq_mul_inv]

theorem twoRadii_value :
    outerValue (twoRadii r b t) r (fun x => x ^ 2) = t * b := by
  rw [outerValue, twoRadii_integral hr hb ht, outerWeight,
    indicator_of_notMem (show r ∉ outside r by simp [outside, abs_of_pos hr]),
    indicator_of_mem (show b ∈ outside r by
      simpa only [outside, mem_ofPred_eq, abs_of_pos (hr.trans hb.1)] using hb.1)]
  rw [mul_zero, mul_zero, zero_add, reciprocal_square, abs_of_pos (hr.trans hb.1)]

theorem twoRadii_zero :
    zeroCost (twoRadii r b t) = ((1 - t) * r + t * b) / ((1 - t) / r + t / b) := by
  have hf : inverseMass (twoRadii r b t) ≠ ∞ := by
    apply inverseMass_finite.mpr
    constructor
    · rw [twoRadii, contaminate_zero ht]
      simp [hr.ne', (hr.trans hb.1).ne']
    apply Integrable.integrableOn
    rw [twoRadii, contaminate]
    apply Integrable.add_measure
    all_goals exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  rw [zeroCost, inverseMass_real hf, twoRadii_integral hr hb ht,
    twoRadii_integral hr hb ht]
  simp only [reciprocalWeight, abs_of_pos hr, abs_of_pos (hr.trans hb.1), div_eq_mul_inv]

end Rati.SLT.DiscountProbe.ProbePlan
