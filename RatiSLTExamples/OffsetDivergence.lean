/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FiniteOffset
import RatiSLTExamples.CutoffPrior

/-! # KL at a price a few widths from the transition

The scaled oracle threshold is t − u + o(1). The cubic
error in its squared approximation to twice the divergence
tends to zero throughout the price window.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem InWindow.oracle_range (hw : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1) :
    CubicRange (fisherScale S) (fun n => fisherScale S n * switchPoint (C n)) := by
  obtain ⟨a, ha, b, _, he⟩ := hw.factors hi hs
  have hr : CubicRange (fisherScale S) (fun n => √(log (S.exposure n))) :=
    log_cubic_range hs.exposure (fun n => (show S.exposure n ≤ 4 * S.exposure n by
      linarith only [S.exposure_nonneg n]).trans (S.fisher_lower n))
  exact hr.compare (K := b) (tendsto_atTop_mono' _ (he.mono fun _ hn => hn.2.1)
    (hr.grow.const_mul_atTop ha)) (he.mono fun _ hn => hn.2.2)

theorem InWindow.kl_error (hw : InWindow S C) (hi : BoundedInfo S) (hs : Pooled S 1) :
    Tendsto (fun n => switchKL S n (C n) - (fisherScale S n * switchPoint (C n)) ^ 2 / 2)
      atTop (𝓝 0) := by
  obtain ⟨A, ha, he⟩ := switch_cubic hi
  have hh := (hw.oracle_range hi hs).cube.const_mul A
  rw [mul_zero] at hh
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [(hw.grows hs).eventually (eventually_ge_atTop 2),
    hs.fisher.eventually (eventually_gt_atTop 0)] with n hc hj
  have hp : 0 < switchPoint (C n) := by unfold switchPoint; positivity
  have hb : S.exposure n ≤ S.contaminationFisher n := by
    linarith only [S.exposure_nonneg n, S.fisher_lower n]
  unfold fisherScale
  rw [Function.comp_apply, mul_pow, sq_sqrt hj.le,
    show S.contaminationFisher n * switchPoint (C n) ^ 2 / 2 =
    switchPoint (C n) ^ 2 / 2 * S.contaminationFisher n by ring]
  refine (he n _ hc).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb ha.le) (by positivity : 0 ≤ switchPoint (C n) ^ 3)).trans_eq ?_)
  rw [mul_pow, pow_succ (√(S.contaminationFisher n)) 2, sq_sqrt hj.le]
  field_simp

theorem AtOffset.oracle (h : AtOffset S C u) :
    Tendsto (fun n => fisherScale S n * switchPoint (C n) - √(log (S.exposure n)))
      atTop (𝓝 (-u)) := by
  have hh := ((offset_margin h.bounded h.pooled h.offset).add
    (h.window.oracle_error h.bounded h.pooled)).neg
  simpa only [priceMargin, sub_add_sub_cancel, neg_sub, add_zero] using hh

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
