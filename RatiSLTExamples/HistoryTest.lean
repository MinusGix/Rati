/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryElimination
import RatiSLTExamples.HistoryRisk

/-!
# A consistent test of a fair history

Use the two integer summaries to asymptotically accept the fair null
and reject every fixed nonzero signal through the critical exponent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning BinaryEvidence Set Filter
open scoped Topology

def accept (n : ℕ) (a : Row n) := max 0 (1 - Real.sqrt (logSize n) * (rule n a) ^ 2)

theorem accept_mem (n : ℕ) (a : Row n) : accept n a ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem accept_fair :
    Tendsto (fun n => (reference n).expect (fun a => 1 - accept n a)) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := 144 / curvature ^ 2)).div_atTop
    (Real.tendsto_sqrt_atTop.comp logSize_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => Finset.sum_nonneg fun a _ =>
      mul_nonneg ((reference _).nonneg a) (sub_nonneg.mpr (accept_mem n a).2)) ?_
  filter_upwards [eventually_ge_atTop 1, logSize_atTop.eventually (eventually_ge_atTop 4)]
    with n hn hl
  have he : (reference n).expect (fun a => rule n a ^ 2) ≤ 144 / curvature ^ 2 / logSize n := by
    have h := rule_upper hn hl (show ((0 : ℝ), (0 : ℝ)) ∈ domain by norm_num [domain])
    have hx : predictor n (0, 0) = (fun _ : Fin n => (0 : ℝ) * 0) := by
      ext i
      simp [predictor]
    rw [mse, hx] at h
    simp only [sub_zero] at h
    exact h
  have h (a : Row n) : 1 - accept n a ≤ Real.sqrt (logSize n) * (rule n a) ^ 2 :=
    sub_le_comm.mp (le_max_right _ _)
  refine ((reference n).expect_mono h).trans ?_
  rw [ProbDist.expect_const_mul]
  refine (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans_eq ?_
  have hp : 0 < logSize n := by linarith
  rw [Function.comp_apply, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity),
    mul_right_comm, ← sq, Real.sq_sqrt hp.le, mul_comm]

theorem accept_alternative {w : ℝ × ℝ} (hw : w ∈ domain) (hx : w.1 ≠ 0) :
    Tendsto (fun n => (BinaryRegression.law (predictor n w)).expect (accept n)) atTop (𝓝 0) := by
  have ht := (mse_limit hw).const_mul (4 / w.1 ^ 2)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun n => Finset.sum_nonneg fun a _ =>
      mul_nonneg ((BinaryRegression.law _).nonneg _) (accept_mem n a).1) ?_
  filter_upwards [(Real.tendsto_sqrt_atTop.comp logSize_atTop).eventually
    (eventually_ge_atTop (4 / w.1 ^ 2))] with n hn
  unfold mse
  rw [← ProbDist.expect_const_mul]
  refine ProbDist.expect_mono _ fun a => ?_
  have hp := sq_pos_of_ne_zero hx
  have hh := mul_le_mul_of_nonneg_right hn (sq_nonneg (rule n a))
  unfold accept
  refine max_le (by positivity) ?_
  refine (sub_le_sub_left hh 1).trans ?_
  field_simp
  apply div_le_div_of_nonneg_right _ hp.le
  nlinarith [sq_nonneg (w.1 - 2 * rule n a)]

end Rati.SLT.DiscountProbe.Ages
