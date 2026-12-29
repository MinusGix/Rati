/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailRecovery

/-! # Conditional law of the positive magnitude

Condition the magnitude on being strictly positive. The zero measure
is the convention when no positive magnitude is possible. Equality
of these laws is exactly proportionality of the unnormalized tails.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

def positiveLaw (μ : Measure ℝ) := ProbabilityTheory.cond (magnitudeLaw μ) (Ioi 0)

theorem positiveLaw_eq (μ : Measure ℝ) :
    positiveLaw μ = (magnitudeTail μ 0 univ)⁻¹ • magnitudeTail μ 0 := by
  rw [positiveLaw, ProbabilityTheory.cond, magnitudeTail, Measure.restrict_apply_univ]

theorem SamePositiveLaw.conditional (h : SamePositiveLaw μ ν) :
    positiveLaw μ = positiveLaw ν := by
  obtain ⟨k, hk, hh⟩ := h
  have hk' := ENNReal.ofReal_ne_zero_iff.mpr hk
  rw [positiveLaw_eq, positiveLaw_eq, hh, smul_apply, smul_eq_mul,
    ENNReal.mul_inv (Or.inl hk') (Or.inl ENNReal.ofReal_ne_top), smul_smul,
    mul_comm (ENNReal.ofReal k)⁻¹, ENNReal.inv_mul_cancel_right hk' ENNReal.ofReal_ne_top]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem positiveLaw_mass (μ : Measure ℝ) [IsFiniteMeasure μ] :
    magnitudeTail μ 0 univ • positiveLaw μ = magnitudeTail μ 0 := by
  rw [positiveLaw_eq]
  by_cases hz : magnitudeTail μ 0 univ = 0
  · rw [hz, zero_smul, Measure.measure_univ_eq_zero.mp hz]
  rw [smul_smul, ENNReal.mul_inv_cancel hz (measure_ne_top _ _), one_smul]

theorem positiveLaw_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    positiveLaw μ = 0 ↔ magnitudeTail μ 0 univ = 0 := by
  rw [Measure.measure_univ_eq_zero]
  constructor
  · intro hh
    rw [← positiveLaw_mass μ, hh, smul_zero]
  intro hh
  rw [positiveLaw_eq, hh, smul_zero]

theorem samePositiveLaw_iff : SamePositiveLaw μ ν ↔ positiveLaw μ = positiveLaw ν := by
  refine ⟨SamePositiveLaw.conditional, fun he => ?_⟩
  have hz : magnitudeTail μ 0 univ = 0 ↔ magnitudeTail ν 0 univ = 0 := by
    rw [← positiveLaw_zero μ, ← positiveLaw_zero ν, he]
  by_cases hm : magnitudeTail μ 0 univ = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [Measure.measure_univ_eq_zero.mp hm, Measure.measure_univ_eq_zero.mp (hz.mp hm),
      smul_zero]
  have hn := mt hz.mpr hm
  have hp := ENNReal.toReal_pos hm (measure_ne_top _ _)
  have hq := ENNReal.toReal_pos hn (measure_ne_top _ _)
  refine ⟨_, div_pos hp hq, ?_⟩
  rw [ENNReal.ofReal_div_of_pos hq, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _), div_eq_mul_inv, ← smul_smul,
    ← positiveLaw_eq ν, ← he, positiveLaw_mass]

theorem samePositiveLaw_unit (hm : μ unitInterval = 1) (hn : ν unitInterval = 1)
    (hz : μ {0} = 0) (hw : ν {0} = 0) :
    SamePositiveLaw μ ν ↔ magnitudeLaw μ = magnitudeLaw ν := by
  rw [samePositiveLaw_iff, positiveLaw_eq, positiveLaw_eq, magnitudeTail_eq hz,
    magnitudeTail_eq hw, magnitudeLaw_total, magnitudeLaw_total, hm, hn, inv_one,
    one_smul, one_smul]

end Rati.SLT.ProductModel.Edge
