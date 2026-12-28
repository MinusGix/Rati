/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

private def gap (u f g : Ω → ℝ) (x y : Ω) :=
  (u y - u x) * (f x * g y - g x * f y)

private def row (P : Measure Ω) (u f g : Ω → ℝ) (x : Ω) :=
  f x * (∫ y, u y * g y ∂P) + (u x * g x) * (∫ y, f y ∂P) -
  (g x * (∫ y, u y * f y ∂P) + (u x * f x) * (∫ y, g y ∂P))

private theorem gap_row (hf : MeanWeight P u f) (hg : MeanWeight P u g) (x : Ω) :
    Integrable (gap u f g x) P ∧ (∫ y, gap u f g x y ∂P) = row P u f g x := by
  have he : gap u f g x = fun y =>
      (f x * (u y * g y) + (u x * g x) * f y) -
      (g x * (u y * f y) + (u x * f x) * g y) := by
    funext y
    unfold gap
    ring
  rw [he]
  have ha : Integrable (fun y => f x * (u y * g y) + (u x * g x) * f y) P :=
    (hg.report.const_mul _).add (hf.weight.const_mul _)
  have hb : Integrable (fun y => g x * (u y * f y) + (u x * f x) * g y) P :=
    (hf.report.const_mul _).add (hg.weight.const_mul _)
  refine ⟨ha.sub hb, ?_⟩
  rw [integral_sub ha hb, integral_add (hg.report.const_mul _) (hf.weight.const_mul _),
    integral_add (hf.report.const_mul _) (hg.weight.const_mul _)]
  simp only [integral_const_mul, row]

private theorem row_mean (hf : MeanWeight P u f) (hg : MeanWeight P u g) :
    Integrable (row P u f g) P ∧ (∫ x, row P u f g x ∂P) = 2 *
      ((∫ x, u x * g x ∂P) * (∫ x, f x ∂P) - (∫ x, u x * f x ∂P) * (∫ x, g x ∂P)) := by
  have ha : Integrable (fun x => f x * (∫ y, u y * g y ∂P) +
      (u x * g x) * (∫ y, f y ∂P)) P := (hf.weight.mul_const _).add (hg.report.mul_const _)
  have hb : Integrable (fun x => g x * (∫ y, u y * f y ∂P) +
      (u x * f x) * (∫ y, g y ∂P)) P := (hg.weight.mul_const _).add (hf.report.mul_const _)
  refine ⟨ha.sub hb, ?_⟩
  unfold row
  rw [integral_sub ha hb, integral_add (hf.weight.mul_const _) (hg.report.mul_const _),
    integral_add (hg.weight.mul_const _) (hf.report.mul_const _),
    integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
  ring

theorem le (hf : MeanWeight P u f) (hg : MeanWeight P u g)
    (h : ∀ᵐ x ∂P, ∀ᵐ y ∂P, 0 ≤ (u y - u x) * (f x * g y - g x * f y)) :
    weightedMean P u f ≤ weightedMean P u g := by
  have hh : 0 ≤ᵐ[P] row P u f g := h.mono fun x hx =>
    (integral_nonneg_of_ae hx).trans_eq (hf.gap_row hg x).2
  have hi := (integral_nonneg_of_ae hh).trans_eq (hf.row_mean hg).2
  rw [weightedMean, weightedMean, div_le_div_iff₀ hf.pos hg.pos]
  linarith only [hi]

private theorem positive [NeZero P] {a : Ω → ℝ} (ha : Integrable a P)
    (hh : ∀ᵐ x ∂P, 0 < a x) : 0 < ∫ x, a x ∂P := by
  have h : 0 ≤ᵐ[P] a := hh.mono fun _ hx => hx.le
  apply lt_of_le_of_ne (integral_nonneg_of_ae h)
  intro hz
  obtain ⟨x, h₁, h₂⟩ := (hh.and ((integral_eq_zero_iff_of_nonneg_ae h ha).mp hz.symm)).exists
  exact h₁.ne' h₂

theorem lt (hf : MeanWeight P u f) (hg : MeanWeight P u g)
    (h : ∀ᵐ x ∂P, ∀ᵐ y ∂P, 0 < (u y - u x) * (f x * g y - g x * f y)) :
    weightedMean P u f < weightedMean P u g := by
  have _ : NeZero P := ⟨fun hz => hf.pos.ne (by simp [hz])⟩
  have hh : ∀ᵐ x ∂P, 0 < row P u f g x := h.mono fun x hx =>
    (positive (hf.gap_row hg x).1 hx).trans_eq (hf.gap_row hg x).2
  have hi := (positive (hf.row_mean hg).1 hh).trans_eq (hf.row_mean hg).2
  rw [weightedMean, weightedMean, div_lt_div_iff₀ hf.pos hg.pos]
  linarith only [hi]

end MeanWeight
end Rati.Learning
