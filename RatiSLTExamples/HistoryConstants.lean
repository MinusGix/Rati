/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductConstant
import RatiSLTExamples.HistoryFactor
import RatiSLTExamples.HistoryTails

/-!
# Exact leading constants under an unknown speed

Put T = log B at the fastest allowed decay. On fair records,
twice the Bayes factor is T with a bounded mean absolute error.
The latent and model-averaged squared reward costs are both
1/T, with mean absolute errors of order at most 1/T². At any
fixed prior odds 1 to ρ, posterior direct-model probability has
leading term (2/ρ)/T with the same remainder order.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence Rati.Learning
open scoped Topology

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {b p q ρ : ℝ}

theorem gap_mean_upper (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q)
    (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b) :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      (reference n).expect (directGap ν b n) ≤ C * (Real.log n)⁻¹ := by
  have h := joint_moment_upper (f := id) ShiftedQuadratic.square_exponents (by norm_num)
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne measurable_id hν hb
    (fun _ hw => abs_le.mpr hw) ha (le_refl 0) zero_le_one
  simpa only [jointMoment, productCost, Real.rpow_zero, one_mul, momentScale,
    neg_zero, gapMoment, directGap, ProductModel.unitInterval, Real.rpow_neg_one] using h

variable (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q)
  (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include hν hb ha

theorem errorBound_mean :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop, (reference n).expect (errorBound ν b n) ≤ M := by
  obtain ⟨C, hC, _, _, hu⟩ := endpoint_mean_upper
  obtain ⟨D, hD, ht⟩ := gap_mean_upper hν hb ha
  refine ⟨C + (2 * Real.exp (1/2) + 2 * D), by positivity, ?_⟩
  filter_upwards [ht, (endpoint_atTop hb).eventually (eventually_gt_atTop 1),
    log_n_atTop.eventually (eventually_gt_atTop 0), eventually_ge_atTop 1,
    logSize_atTop.eventually (eventually_ge_atTop 4)] with n hn he hl hn' hs
  have hd := (hu b hb n hn' hs he (fun _ => ν)
    (fun _ => inferInstance) (fun _ => ha)).1
  have hp := zero_lt_one.trans he
  unfold errorBound
  rw [ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_add, ProbDist.expect_const,
    ProbDist.expect_const_mul, ProbDist.expect_const_mul]
  refine add_le_add ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · exact (mul_le_mul_of_nonneg_left hd hp.le).trans_eq (by field_simp)
  · exact (mul_le_mul_of_nonneg_left hn hl.le).trans_eq (by field_simp)

theorem bayes_factor_mean :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
      (reference n).expect (fun a => |2 * bayesFactor ν n a - Real.log (endpointStrength b n)|)
        ≤ M := by
  obtain ⟨M, hM, ht⟩ := errorBound_mean hν hb ha
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht, eventually_ge_atTop 1] with n hn hn'
  exact ((reference n).expect_mono (factor_error hb ha hn')).trans hn

omit hν hb ha in
def HasLeading (b : ℝ) (Y : Weight) (c : ℝ) : Prop :=
  ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
    let T := Real.log (endpointStrength b n)
    (reference n).expect (fun a => |Y n a - c / T|) ≤ M / T ^ 2

private theorem leading_of_error {Y : Weight} {c A : ℝ} (hA : 0 < A)
    (h : ∀ n, 1 ≤ n → ∀ a : Row n,
      let T := Real.log (endpointStrength b n)
      T * |T * Y n a - c| ≤ A * (1 + errorBound ν b n a)) : HasLeading b Y c := by
  obtain ⟨M, hM, ht⟩ := errorBound_mean hν hb ha
  refine ⟨A * (1+M), by positivity, ?_⟩
  filter_upwards [ht, (endpoint_atTop hb).eventually (eventually_gt_atTop 1),
    eventually_ge_atTop 1] with n hn he hn'
  intro T
  have hp : 0 < T := Real.log_pos he
  have hu := (reference n).expect_mono (h n hn')
  rw [ProbDist.expect_const_mul, ProbDist.expect_const_mul, ProbDist.expect_add,
    ProbDist.expect_const] at hu
  rw [← ProbDist.expect_const_mul] at hu
  rw [le_div_iff₀ (by positivity), ← ProbDist.expect_mul_const]
  refine le_trans ((reference n).expect_mono ?_)
    (hu.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) hA.le))
  intro a
  change |Y n a - c / T| * T ^ 2 ≤ T * |T * Y n a - c|
  rw [show Y n a - c/T = (T * Y n a - c)/T by field_simp, abs_div, abs_of_pos hp]
  apply le_of_eq
  field_simp

omit hν in
private theorem error_components {n : ℕ} (hn : 1 ≤ n) (a : Row n) :
    endpointStrength b n * ProductModel.directCost (blend ν a) ≤ errorBound ν b n a := by
  have hg := gap_nonneg hb ha a
  have hl := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  rw [← direct_model (support_speeds hb ha), errorBound]
  exact le_add_of_nonneg_right (by positivity)

theorem latent_leading : HasLeading b (fullLatent ν) 1 := by
  have hs := support_speeds hb ha
  refine leading_of_error hν hb ha (by norm_num : (0 : ℝ) < 80) fun n hn a => ?_
  rw [latent_model hs]
  exact ProductModel.latent_error (continuous_blend ν a) (blend_pos hs a) (endpoint_one hn b)
    (factor_error hb ha hn a) (error_components hb ha hn a)

theorem model_leading (hρ : 0 < ρ) : HasLeading b (modelProb ν ρ) (2/ρ) := by
  have hs := support_speeds hb ha
  refine leading_of_error hν hb ha
    (by positivity : 0 < 20 * (1 + 2/ρ) ^ 2) fun n hn a => ?_
  exact ProductModel.prob_error (continuous_blend ν a) (blend_pos hs a) (endpoint_one hn b)
    (factor_error hb ha hn a) (error_components hb ha hn a) hρ

theorem averaged_leading (hρ : 0 < ρ) : HasLeading b (averaged ν ρ) 1 := by
  have hs := support_speeds hb ha
  refine leading_of_error hν hb ha
    (by unfold ProductModel.averageConstant; positivity : 0 < ProductModel.averageConstant ρ)
    fun n hn a => ?_
  exact ProductModel.average_error (continuous_blend ν a) (blend_pos hs a) (endpoint_one hn b)
    (factor_error hb ha hn a) (error_components hb ha hn a) hρ

end Rati.SLT.DiscountProbe.Ages
