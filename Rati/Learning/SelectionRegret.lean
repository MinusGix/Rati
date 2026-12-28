/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionBounds

/-! # An exact regret identity for selecting records

Excess selected loss times the inclusion probability equals
the mean change in inclusion weighted by distance to the cutoff.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W U T V : Ω → ℝ} {x y w v u : ℝ}

def regret (P : Measure Ω) (W V U : Ω → ℝ) (ω : Ω) :=
  |V ω - minimum P W V| * |U ω - optimal P W V ω|

theorem regret_eq (hu : u ∈ Icc w 1) (x v : ℝ) :
    |v - x| * |u - cutoff x w v| = (v - x) * u - residual x w v := by
  rw [residual_eq (hu.1.trans hu.2), ← mul_sub, ← abs_mul]
  exact abs_of_nonneg (by
    rw [mul_sub, ← residual_eq (hu.1.trans hu.2)]
    exact sub_nonneg.mpr (residual_le hu _ _))

namespace Problem

variable (h : Problem P W V)
include h

theorem regret_mean (hm : Measurable U) (hu : ∀ ω, U ω ∈ Icc (W ω) 1) :
    Integrable (regret P W V U) P ∧
    (∫ ω, regret P W V U ω ∂P) =
      (weightedMean P V U - minimum P W V) * ∫ ω, U ω ∂P := by
  let x := minimum P W V
  have hw := h.weight hm hu
  have he : regret P W V U = fun ω =>
      (V ω * U ω - x * U ω) - residual x (W ω) (V ω) := by
    ext ω
    exact (regret_eq (hu ω) x _).trans (by rw [sub_mul])
  have hi : Integrable (fun ω => V ω * U ω - x * U ω) P := hw.report.sub (hw.weight.const_mul x)
  rw [he]
  refine ⟨hi.sub (h.integrable_residual x), ?_⟩
  rw [integral_sub hi (h.integrable_residual x), integral_sub hw.report (hw.weight.const_mul _),
    integral_const_mul, show (∫ ω, residual x (W ω) (V ω) ∂P) = 0 from h.minimum_eq, sub_zero,
    sub_mul, weightedMean, div_mul_cancel₀ _ hw.pos.ne']

theorem regret_bound (hm : Measurable U) (hu : ∀ ω, U ω ∈ Icc (W ω) 1) :
    (∫ ω, regret P W V U ω ∂P) ≤ weightedMean P V U - minimum P W V := by
  rw [(h.regret_mean hm hu).2]
  apply mul_le_of_le_one_right (sub_nonneg.mpr (h.lower hm hu))
  have he := integral_mono (h.weight hm hu).weight (integrable_const (1 : ℝ))
    (fun ω => (hu ω).2)
  rwa [integral_const, probReal_univ, one_smul] at he

omit [IsProbabilityMeasure P] in
theorem two_rules (hu : ∀ ω, U ω ∈ Icc (W ω) 1) (ht : ∀ ω, T ω ∈ Icc (W ω) 1)
    (x : ℝ) (ω : Ω) :
    |V ω - x| * |U ω - T ω| ≤
      regret P W V U ω + regret P W V T ω + |minimum P W V - x| := by
  have hd : |U ω - T ω| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [(hu ω).1, (hu ω).2, (ht ω).1, (ht ω).2, (h.floor_mem ω).1]
  have he := abs_sub_le (U ω) (optimal P W V ω) (T ω)
  rw [abs_sub_comm (optimal P W V ω) (T ω)] at he
  refine (mul_le_mul_of_nonneg_right (abs_sub_le _ (minimum P W V) _) (abs_nonneg _)).trans ?_
  rw [add_mul, regret, regret, ← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    (mul_le_of_le_one_right (abs_nonneg _) hd)

end Problem
end Rati.Learning.Selection
