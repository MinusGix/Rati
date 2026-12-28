/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IntegralOrder

/-! # Comparing decisions by likelihood ratio order

The input is a comparison on pairs of observations. It is enough for
the relative weight to increase along the report, with no total order
on the underlying observations and no need to divide at a zero weight.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g u : Ω → ℝ}

def weightedMean (P : Measure Ω) (u f : Ω → ℝ) :=
  (∫ x, u x * f x ∂P) / ∫ x, f x ∂P

/-- The normalization and integrability requirements on a weight. -/
structure MeanWeight (P : Measure Ω) (u f : Ω → ℝ) : Prop where
  weight : Integrable f P
  report : Integrable (fun x => u x * f x) P
  pos : 0 < ∫ x, f x ∂P

namespace MeanWeight

variable (hf : MeanWeight P u f) (hg : MeanWeight P u g)
include hf hg

theorem pairs : IntegrablePairs P 1 u f g := by
  refine ⟨?_, ?_, hf.report, hg.report⟩
  · simpa only [Pi.one_apply, one_mul] using hf.weight
  simpa only [Pi.one_apply, one_mul] using hg.weight

theorem le (h : ∀ᵐ x ∂P, ∀ᵐ y ∂P, 0 ≤ (u y - u x) * (f x * g y - g x * f y)) :
    weightedMean P u f ≤ weightedMean P u g := by
  have hh := (hf.pairs hg).le (by simpa only [pairDet, Pi.one_apply, one_mul, mul_one] using h)
  rw [weightedMean, weightedMean, div_le_div_iff₀ hf.pos hg.pos]
  simpa only [Pi.one_apply, one_mul] using hh

theorem eq_iff (h : ∀ᵐ x ∂P, ∀ᵐ y ∂P, 0 ≤ (u y - u x) * (f x * g y - g x * f y)) :
    weightedMean P u f = weightedMean P u g ↔
      ∀ᵐ x ∂P, ∀ᵐ y ∂P, u y = u x ∨ f x * g y = g x * f y := by
  have hh := (hf.pairs hg).eq_iff (by
    simpa only [pairDet, Pi.one_apply, one_mul, mul_one] using h)
  rw [weightedMean, weightedMean, div_eq_div_iff hf.pos.ne' hg.pos.ne']
  simpa only [pairDet, Pi.one_apply, one_mul, mul_one, mul_eq_zero, sub_eq_zero] using hh

theorem lt (h : ∀ᵐ x ∂P, ∀ᵐ y ∂P, 0 < (u y - u x) * (f x * g y - g x * f y)) :
    weightedMean P u f < weightedMean P u g := by
  have _ : NeZero P := ⟨fun hz => hf.pos.ne (by simp [hz])⟩
  have hh := (hf.pairs hg).lt (by simpa only [pairDet, Pi.one_apply, one_mul, mul_one] using h)
  rw [weightedMean, weightedMean, div_lt_div_iff₀ hf.pos hg.pos]
  simpa only [Pi.one_apply, one_mul] using hh

end MeanWeight
end Rati.Learning
