/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectConcentration

/-! # Inverse absolute reward under an arbitrary prior

The extended integral assigns infinite weight to an atom at zero.
The real-valued reciprocal used in posterior integrals is zero at
the origin, so a separate atom condition is essential.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {x : ℝ}

def inverseMass (μ : Measure ℝ) :=
  ∫⁻ x in unitInterval, (ENNReal.ofReal |x|)⁻¹ ∂μ

def reciprocalWeight (x : ℝ) := |x|⁻¹

theorem reciprocal_nonneg (x : ℝ) : 0 ≤ reciprocalWeight x := inv_nonneg.mpr (abs_nonneg _)

theorem reciprocal_pos (hx : x ≠ 0) : 0 < reciprocalWeight x := inv_pos.mpr (abs_pos.mpr hx)

theorem reciprocal_measurable : Measurable reciprocalWeight := by
  unfold reciprocalWeight
  fun_prop

theorem ae_reward_ne : (∀ᵐ x ∂μ.restrict unitInterval, x ≠ 0) ↔ μ {0} = 0 := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  change μ.restrict unitInterval {0} = 0 ↔ _
  rw [Measure.restrict_apply (measurableSet_singleton 0),
    singleton_inter_of_mem (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)]

theorem no_atom_at_zero_of_finite (hf : inverseMass μ ≠ ∞) : μ {0} = 0 := by
  apply ae_reward_ne.mp
  have he := ae_lt_top (f := fun x : ℝ => (ENNReal.ofReal |x|)⁻¹) (by fun_prop) hf
  filter_upwards [he] with x hx h
  simp [h] at hx

theorem inverseMass_eq (hz : μ {0} = 0) :
    inverseMass μ = ∫⁻ x in unitInterval, ENNReal.ofReal (reciprocalWeight x) ∂μ := by
  refine lintegral_congr_ae ?_
  filter_upwards [ae_reward_ne.mpr hz] with x hx
  exact (ENNReal.ofReal_inv_of_pos (abs_pos.mpr hx)).symm

theorem inverseMass_finite :
    inverseMass μ ≠ ∞ ↔ μ {0} = 0 ∧ IntegrableOn reciprocalWeight unitInterval μ := by
  constructor
  · intro he
    have hz := no_atom_at_zero_of_finite he
    refine ⟨hz, reciprocal_measurable.aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ reciprocal_nonneg)).mpr
    rwa [← inverseMass_eq hz, lt_top_iff_ne_top]
  rintro ⟨hz, hi⟩
  rw [inverseMass_eq hz, ← lt_top_iff_ne_top]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ reciprocal_nonneg)).mp hi.2

theorem inverseMass_real (hf : inverseMass μ ≠ ∞) :
    (inverseMass μ).toReal = ∫ x in unitInterval, reciprocalWeight x ∂μ := by
  rw [inverseMass_eq (no_atom_at_zero_of_finite hf),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ reciprocal_nonneg)
      reciprocal_measurable.aestronglyMeasurable]

theorem inverseMass_one (μ : Measure ℝ) : μ unitInterval ≤ inverseMass μ := by
  calc
    _ = ∫⁻ _ in unitInterval, (1 : ℝ≥0∞) ∂μ := by simp
    _ ≤ _ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))]
        with x hx
      rw [← ENNReal.inv_le_inv, inv_inv, inv_one]
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (abs_le.mpr hx)

theorem reciprocal_integral_pos (hμ : μ unitInterval ≠ 0) (hf : inverseMass μ ≠ ∞) :
    0 < ∫ x in unitInterval, reciprocalWeight x ∂μ := by
  rw [← inverseMass_real hf]
  exact ENNReal.toReal_pos (ne_of_gt ((pos_iff_ne_zero.mpr hμ).trans_le (inverseMass_one _))) hf

end Rati.SLT.ProductModel
