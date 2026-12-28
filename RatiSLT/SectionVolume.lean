/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Prior mass bounds from sections of a product
-/

noncomputable section
namespace Rati.SLT.SectionVolume

open MeasureTheory Set
open scoped ENNReal

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} [IsFiniteMeasure μ] {ν : Measure V} [IsFiniteMeasure ν]
  {S : Set (U × V)} {T : Set V} {c : ℝ}

def fiber (S : Set (U × V)) (y : V) := {x : U | (x,y) ∈ S}

theorem lower (hs : MeasurableSet S) (ht : MeasurableSet T) (hc : 0 ≤ c)
    (h : ∀ y ∈ T, c ≤ μ.real (fiber S y)) : c * ν.real T ≤ (μ.prod ν).real S := by
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ENNReal.ofReal_mul hc,
    ofReal_measureReal,ofReal_measureReal,Measure.prod_apply_symm hs,
    ← lintegral_indicator_const ht]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ T
  · rw [indicator_of_mem hy]
    have he := ENNReal.ofReal_le_ofReal (h y hy)
    rw [ofReal_measureReal] at he
    exact he
  rw [indicator_of_notMem hy]
  exact bot_le

theorem upper (hs : MeasurableSet S) (ht : MeasurableSet T) (hc : 0 ≤ c)
    (h : ∀ᵐ y ∂ν, μ.real (fiber S y) ≤ c ∧ (y ∉ T → μ.real (fiber S y) = 0)) :
    (μ.prod ν).real S ≤ c * ν.real T := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc measureReal_nonneg),
    ENNReal.ofReal_mul hc,ofReal_measureReal,ofReal_measureReal,Measure.prod_apply_symm hs,
    ← lintegral_indicator_const ht]
  refine lintegral_mono_ae ?_
  filter_upwards [h] with y hy
  change μ (fiber S y) ≤ _
  rw [← ofReal_measureReal]
  by_cases he : y ∈ T
  · rw [indicator_of_mem he]
    exact ENNReal.ofReal_le_ofReal hy.1
  rw [indicator_of_notMem he,hy.2 he,ENNReal.ofReal_zero]

end Rati.SLT.SectionVolume
