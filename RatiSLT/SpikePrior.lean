/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeScale

/-! # A prior with positive mass at the truth

Its sublevel exponents are (0,1) regardless of the alternatives.
Multiplication by a cost zero at the atom removes the atom entirely.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set Asymptotics
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {K g : W → ℝ} {w₀ : W}

theorem finite_add (w₀ : W) (hμ : μ S ≠ ⊤) : (Measure.dirac w₀ + μ) S ≠ ⊤ := by
  rw [add_apply]
  exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hμ⟩

theorem exponents_of_mass (hμ : μ S ≠ ⊤) (hp : 0 < μ (S ∩ {w | K w = 0})) :
    HasLLCExponentsOn μ S K 0 1 := by
  let A := S ∩ {w | K w = 0}
  have ha : 0 < μ.real A :=
    ENNReal.toReal_pos hp.ne' (measure_ne_top_of_subset inter_subset_left hμ)
  have he (ε : ℝ) : llcScale 0 1 ε = 1 := by simp [llcScale]
  constructor
  · refine IsBigO.of_bound (μ.real S) ?_
    filter_upwards with ε
    rw [Real.norm_eq_abs, abs_of_nonneg (sublevelVol_nonneg _ _ _ _), he, norm_one, mul_one]
    exact measureReal_mono inter_subset_left hμ
  · refine IsBigO.of_bound (μ.real A)⁻¹ ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [he, norm_one, Real.norm_eq_abs, abs_of_nonneg (sublevelVol_nonneg _ _ _ _),
      le_inv_mul_iff₀ ha, mul_one]
    exact measureReal_mono (fun w hw => ⟨hw.1, hw.2.le.trans (le_of_lt hε)⟩)
      (measure_ne_top_of_subset inter_subset_left hμ)

theorem exponents_add (hw : w₀ ∈ S) (hz : K w₀ = 0) (hμ : μ S ≠ ⊤) :
    HasLLCExponentsOn (Measure.dirac w₀ + μ) S K 0 1 := by
  apply exponents_of_mass (finite_add w₀ hμ)
  rw [add_apply, Measure.dirac_apply_of_mem (show w₀ ∈ S ∩ {w | K w = 0} from ⟨hw, hz⟩)]
  exact add_pos_of_pos_of_nonneg one_pos bot_le

theorem weighted_add (μ : Measure W) (hg : Measurable g) (hz : g w₀ = 0) :
    weightedPrior (Measure.dirac w₀ + μ) g = weightedPrior μ g := by
  unfold weightedPrior
  rw [withDensity_add_measure, dirac_withDensity' hg.ennreal_ofReal, hz, ENNReal.ofReal_zero,
    zero_smul, zero_add]

/-- The exponents of the alternatives are independent of their fixed
prior odds. This also applies to the decision-weighted prior. -/
theorem scale_prior {l m r : ℝ} (h : HasLLCExponentsOn μ S K l m) (hr : 0 < r) :
    HasLLCExponentsOn (ENNReal.ofReal r • μ) S K l m := by
  have he : sublevelVol (ENNReal.ofReal r • μ) S K =
      fun t => r * sublevelVol μ S K t := by
    ext t
    rw [sublevelVol, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr.le]
    rfl
  rw [HasLLCExponentsOn, he]
  exact IsTheta.const_mul_left hr.ne' h

end Rati.SLT.Spike
