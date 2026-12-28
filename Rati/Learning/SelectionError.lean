/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionBounds

/-! # Choosing the cutoff rule using an approximate loss

The cost of using the wrong cutoff decision is at most the error
in the centered loss. This bound needs no margin assumption.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W U V : Ω → ℝ} {x y w v : ℝ}

theorem cutoff_error (hw : w ∈ Icc (0 : ℝ) 1) (x y v u : ℝ) :
    (v - x) * cutoff y w u - residual x w v ≤ |v - u| + |x - y| := by
  let a := cutoff x w v
  let b := cutoff y w u
  have ha : a ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hw.1 (cutoff_mem hw.2 x v)
  have hb : b ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hw.1 (cutoff_mem hw.2 y u)
  have h₁ : |b - a| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
  have h₂ : (u - y) * (b - a) ≤ 0 := by
    have he := residual_le (cutoff_mem hw.2 x v) y u
    rw [residual_eq hw.2] at he
    exact (mul_sub _ _ _).trans_le (sub_nonpos.mpr he)
  rw [residual_eq hw.2, ← mul_sub]
  refine le_trans (b := ((v - u) - (x - y)) * (b - a)) ?_ ?_
  · change (v - x) * (b - a) ≤ _
    linarith only [h₂]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans (abs_sub _ _)

theorem Problem.approximate (h : Problem P W V) (hu : Measurable U)
    (hi : Integrable (fun ω => |V ω - U ω|) P) (y : ℝ) :
    let A := fun ω => cutoff y (W ω) (U ω)
    (weightedMean P V A - minimum P W V) * (∫ ω, W ω ∂P) ≤
      (∫ ω, |V ω - U ω| ∂P) + |minimum P W V - y| := by
  intro A
  let x := minimum P W V
  have hm : Measurable A :=
    measurable_const.ite (measurableSet_le hu measurable_const) h.floor_meas
  have ha (ω) : A ω ∈ Icc (W ω) 1 := cutoff_mem (h.floor_mem ω).2 _ _
  have hw := h.weight hm ha
  have hd : Integrable (fun ω => (V ω - x) * A ω) P := by
    simp only [sub_mul]
    exact hw.report.sub (hw.weight.const_mul x)
  have hj : Integrable (fun ω => |V ω - U ω| + |x - y|) P := hi.add (integrable_const _)
  have he := integral_mono (hd.sub (h.integrable_residual x)) hj
    (fun ω => cutoff_error (Ioc_subset_Icc_self (h.floor_mem ω)) x y (V ω) (U ω))
  simp only [Pi.sub_apply, integral_sub hd (h.integrable_residual x)] at he
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul,
    show (∫ ω, residual x (W ω) (V ω) ∂P) = 0 from h.minimum_eq, sub_zero] at he
  simp only [sub_mul, integral_sub hw.report (hw.weight.const_mul x), integral_const_mul] at he
  have hb := integral_mono h.floor.weight hw.weight (fun ω => (ha ω).1)
  refine (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (h.lower hm ha))).trans ?_
  rw [sub_mul, weightedMean, div_mul_cancel₀ _ hw.pos.ne']
  exact he

end Rati.Learning.Selection
