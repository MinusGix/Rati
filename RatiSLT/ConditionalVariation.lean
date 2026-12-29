/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith

/-! # Binary testing on a common event

For two laws with a density on A, choose the prior that makes the
weighted masses of A equal. The error reduction from retaining the
data inside A is the common mass times the total variation distance
of the two conditional laws. Mathlib's measure distance is the full
variation norm, twice the convention for probability distances.
-/

public section
noncomputable section
namespace Rati.SLT.Testing
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω} {A : Set Ω}
  {f : Ω → ℝ≥0∞}

theorem balanced_error [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hf : Measurable f) (he : P.withDensity f = Q) :
    (∫ s, min 1 (f s).toReal ∂P) = 1 - tvDist Q P / 2 := by
  have hm : ∫⁻ s, f s ∂P = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, he, measure_univ]
  have hi : Integrable f P :=
    ⟨hf.aestronglyMeasurable, by simp [HasFiniteIntegral, hm]⟩
  have ht := integrable_toReal_of_lintegral_ne_top hf.aemeasurable (hm ▸ ENNReal.one_ne_top)
  have ha : (∫ s, (f s).toReal ∂P) = 1 := by
    rw [integral_toReal hf.aemeasurable (ae_lt_top' hf.aemeasurable hi.hasFiniteIntegral.ne),
      hm, ENNReal.toReal_one]
  have hb : Integrable (fun s => |1 - (f s).toReal|) P :=
    ((integrable_const (1 : ℝ)).sub ht).abs
  have h (s : Ω) : min 1 (f s).toReal = (1 + (f s).toReal - |1 - (f s).toReal|) / 2 := by
    rcases le_total 1 (f s).toReal with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  rw [← he, tvDist_withDensity_self_eq_integral hi]
  simp_rw [h]
  have hi' : Integrable (fun s => 1 + (f s).toReal) P := (integrable_const _).add ht
  rw [integral_div, integral_sub hi' hb,
    integral_add (integrable_const _) ht, integral_const, probReal_univ, one_smul, ha]
  ring

variable [IsFiniteMeasure P] [IsFiniteMeasure Q]

omit [IsFiniteMeasure Q] in
theorem conditional_density (hm : MeasurableSet A) (hp : P A ≠ 0)
    (hf : Measurable f) (he : P.withDensity f = Q.restrict A) :
    (P[|A]).withDensity ((P A * (Q A)⁻¹) • f) = Q[|A] := by
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, withDensity_smul_measure,
    withDensity_smul _ hf, ← restrict_withDensity hm, he,
    Measure.restrict_restrict_of_subset (Subset.refl A), smul_smul, ← mul_assoc,
    ENNReal.inv_mul_cancel hp (measure_ne_top _ _), one_mul]

theorem conditional_error (hm : MeasurableSet A) (hp : 0 < P.real A) (hq : 0 < Q.real A)
    (hf : Measurable f) (he : P.withDensity f = Q.restrict A) :
    let a := P.real A
    let b := Q.real A
    (∫ s in A, min (b / (a + b)) ((f s).toReal * (1 - b / (a + b))) ∂P) =
      a * b / (a + b) * (1 - tvDist Q[|A] P[|A] / 2) := by
  have hp' : P A ≠ 0 := fun h => hp.ne' (by simp [measureReal_def, h])
  have hq' : Q A ≠ 0 := fun h => hq.ne' (by simp [measureReal_def, h])
  have : IsProbabilityMeasure P[|A] := cond_isProbabilityMeasure hp'
  have : IsProbabilityMeasure Q[|A] := cond_isProbabilityMeasure hq'
  let g := (P A * (Q A)⁻¹) • f
  have hg : Measurable g := hf.const_smul _
  have he' := balanced_error hg (conditional_density hm hp' hf he)
  let a := P.real A
  let b := Q.real A
  have hs : 0 < a + b := add_pos hp hq
  have h (s : Ω) :
      min (b / (a + b)) ((f s).toReal * (1 - b / (a + b))) =
      (b / (a + b)) * min 1 (g s).toReal := by
    rw [mul_min_of_nonneg _ _ (div_pos hq hs).le, mul_one]
    congr 1
    have hx : (g s).toReal = a * b⁻¹ * (f s).toReal := by
      simp only [g, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
      rfl
    rw [hx]
    have hb : 0 < b := hq
    field_simp
    ring
  change (∫ s in A, min (b / (a + b)) ((f s).toReal * (1 - b / (a + b))) ∂P) =
    a * b / (a + b) * _
  simp_rw [h]
  rw [integral_const_mul, ← he', ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]
  change _ = a * b / (a + b) * (a⁻¹ * _)
  have ha : 0 < a := hp
  field_simp

end Rati.SLT.Testing
