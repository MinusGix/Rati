/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalSupport
import RatiSLTExamples.UniformSpeed

/-!
# Fixed truths under uniform, atomic and mixed speed priors

An interval prior works even at the endpoints, and an atom works
regardless of the rest of the speed prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Metric Set
open scoped Topology ENNReal

variable {a b c : ℝ} {ν : Measure ℝ}

theorem mass_of_atom [IsFiniteMeasure ν] (hb : 0 < ν {b}) :
    PolynomialMass ν b := by
  refine polynomialMass_of_lower (p := 0)
    (ENNReal.toReal_pos hb.ne' (measure_ne_top ν _)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [pow_zero, one_mul]
  exact measureReal_mono (singleton_subset_iff.mpr (mem_closedBall_self
    (le_of_lt (show 0 < r from hr))))

theorem mass_uniform (ha : a < c) (hb : b ∈ Icc a c) :
    PolynomialMass (UnknownSpeed.uniformSpeed ha) b := by
  have hp := sub_pos.mpr ha
  refine polynomialMass_of_lower (p := 1) (inv_pos.mpr hp) ?_
  filter_upwards [Ioo_mem_nhdsGT hp] with r hr
  have hl : r ≤ min (b+r) c - max (b-r) a := by
    rw [le_sub_iff_add_le, le_min_iff]
    constructor <;> rw [← le_sub_iff_add_le', max_le_iff] <;>
      constructor <;> linarith only [hr.1, hr.2, hb.1, hb.2]
  rw [pow_one, measureReal_def, UnknownSpeed.uniformSpeed, ProbabilityTheory.cond,
    smul_apply, Measure.restrict_apply' measurableSet_Icc,
    Real.closedBall_eq_Icc, Icc_inter_Icc, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_ofReal hp.le,
    ENNReal.toReal_ofReal (hr.1.le.trans hl), mul_comm]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

end Rati.SLT.DiscountProbe.Ages.SpeedBand
