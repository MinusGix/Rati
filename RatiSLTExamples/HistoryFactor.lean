/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistorySlices

/-!
# A pathwise interval for the log-sized Bayes factor

The latent model's evidence advantage at zero is (log B)/2 up to
an additive error controlled by two scaled direct posterior losses.
The inequalities themselves hold at every record of positive length.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal

variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {α b : ℝ}

theorem endpoint_one (hn : 1 ≤ n) (α : ℝ) : 1 ≤ endpointStrength α n := by
  rw [endpointStrength, strength_cumulative]
  have h := Finset.single_le_sum (s := Finset.range n)
    (f := fun i => decay α (i+1) ^ 2) (fun _ _ => sq_nonneg _)
    (show 0 ∈ Finset.range n from Finset.mem_range.mpr hn)
  simpa only [Nat.zero_add, decay, Nat.cast_one, Real.one_rpow, one_pow] using h

theorem log_strength_upper (hn : 1 ≤ n) (ha : α ≤ b) :
    Real.log (endpointStrength α n) ≤ Real.log (endpointStrength b n) +
      2 * (Real.log n * UnknownSpeed.speedGap b α) := by
  have h := energy_upper (f := fun _ : Unit => (1 : ℝ)) (z := ((),α)) (b := b) hn ha
  simp only [energy, curve, sequence, mul_one, nestedLoss, one_pow] at h
  have hc : endpointStrength α n ≤ endpointStrength b n *
      Real.exp (Real.log n * (2 * UnknownSpeed.speedGap b α)) := by
    rw [endpointStrength, strength_cumulative]
    linarith only [h]
  have ht := Real.log_le_log (zero_lt_one.trans_le (endpoint_one hn α)) hc
  rw [Real.log_mul (zero_lt_one.trans_le (endpoint_one hn b)).ne' (Real.exp_pos _).ne',
    Real.log_exp] at ht
  linarith only [ht]

theorem slice_factor (hn : 1 ≤ n) (hα : α ∈ Icc 0 b) (a : Row n) :
    sliceLatent a α ≤
      (Real.log (endpointStrength b n) / 2 + Real.exp (1/2)) * sliceDirect a α +
        Real.log n * (UnknownSpeed.speedGap b α * sliceDirect a α) := by
  have he : recordLikelihood a α = likelihood (cumulative (decay α) n) a := rfl
  have hp : 0 < sliceDirect a α :=
    ProductModel.direct_pos (record_continuous a α) (fun _ => BinaryRegression.law_pos _ _)
  have h : sliceLatent a α ≤
      (Real.log (endpointStrength α n) / 2 + Real.exp (1/2)) * sliceDirect a α := by
    rw [sliceLatent, sliceDirect, he]
    exact ProductModel.probe_upper (cumulative_bounded hα.1 _) (endpoint_one hn α) a
  linarith only [h, mul_le_mul_of_nonneg_right (log_strength_upper hn hα.2) hp.le]

omit [IsProbabilityMeasure ν] in
theorem support_speeds (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b) :
    ∀ᵐ α ∂ν, α ∈ speeds := ha.mono fun _ h => ⟨h.1, h.2.trans hb⟩

variable (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include hb ha

theorem factor_upper (hn : 1 ≤ n) (a : Row n) :
    bayesFactor ν n a ≤ Real.log (endpointStrength b n) / 2 + Real.exp (1/2) +
      Real.log n * directGap ν b n a := by
  have hs := support_speeds hb ha
  have hd := direct_swap hs a
  have hl := latent_swap hs a
  have hg := gap_swap hs hb a
  have hu := integral_mono_ae hl.2
    ((hd.2.const_mul _).add (hg.2.const_mul (Real.log n)))
    (ha.mono fun _ h => slice_factor hn h a)
  simp only [Pi.add_apply] at hu
  rw [integral_add (hd.2.const_mul _) (hg.2.const_mul _), integral_const_mul,
    integral_const_mul, ← hl.1, ← hd.1, hg.1] at hu
  have hp := ProductModel.direct_pos (continuous_blend ν a) (blend_pos hs a)
  rw [bayesFactor, ProductModel.factor, div_le_iff₀ hp]
  linarith only [hu]

def errorBound (ν : Measure ℝ) (b : ℝ) (n : ℕ) (a : Row n) :=
  endpointStrength b n * fullDirect ν n a +
    (2 * Real.exp (1/2) + 2 * (Real.log n * directGap ν b n a))

theorem gap_nonneg (a : Row n) : 0 ≤ directGap ν b n a := by
  have hs := support_speeds hb ha
  have hp := ProductModel.direct_pos (continuous_blend ν a) (blend_pos hs a)
  apply nonneg_of_mul_nonneg_left _ hp
  rw [← (gap_swap hs hb a).1]
  exact integral_nonneg fun α => mul_nonneg (le_max_right _ _)
    (ProductModel.direct_pos (record_continuous a α) (fun _ => BinaryRegression.law_pos _ _)).le

theorem factor_error (hn : 1 ≤ n) (a : Row n) :
    |2 * bayesFactor ν n a - Real.log (endpointStrength b n)| ≤ errorBound ν b n a := by
  have hs := support_speeds hb ha
  have hl := ProductModel.factor_lower (continuous_blend ν a) (blend_pos hs a)
    (endpoint_one hn b)
  change Real.log _ - _ * _ ≤ 2 * bayesFactor _ _ _ at hl
  rw [← direct_model hs] at hl
  have hd := (normal_costs hs a).2.1.1
  have hg := gap_nonneg hb ha a
  have hL := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hp := zero_lt_one.trans_le (endpoint_one hn b)
  rw [abs_le, errorBound]
  exact ⟨by linarith only [hl, Real.exp_pos (1/2), mul_nonneg hL hg],
    by linarith only [factor_upper hb ha hn a, mul_nonneg hp.le hd]⟩

end Rati.SLT.DiscountProbe.Ages
