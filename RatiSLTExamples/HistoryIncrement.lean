/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryOdds

/-!
# Relative accuracy of the change from model averaging

Even for a very small latent-model prior, the cost increment above
the direct model's recommendation has a known leading term. Control
the direct posterior speed's second moment to make the comparison
uniform in the prior odds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence Rati.Learning
open ProductModel (price share)
open scoped Topology

variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {b p q : ℝ}

theorem directGap_square (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b) (a : Row n) :
    directGap ν b n a ^ 2 ≤ gapMoment volume ProductModel.unitInterval id ν b 2 n a := by
  let U := ProductModel.unitInterval
  let μ := (volume.restrict U).prod ν
  let F (z : ℝ × ℝ) := recordLikelihood a z.2 z.1
  let g (z : ℝ × ℝ) := UnknownSpeed.speedGap b z.2
  have hg : Measurable g := by unfold g UnknownSpeed.speedGap; fun_prop
  have hi : Integrable F μ := integrable_joint (f := id)
    isCompact_Icc.measure_lt_top.ne measurable_id a
  have h₀ : 0 ≤ F := fun _ => (experiment _ _).nonneg _
  have hg' (k : ℕ) : Integrable (fun z => g z ^ k * F z) μ := by
    refine hi.mono ((hg.pow_const k).aestronglyMeasurable.mul hi.1) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae ha] with z hz
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (show 0 ≤ g z from le_max_right _ _) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
      (le_max_right _ _) (gap_le_one hb hz.1))
  have hj := hg' 1
  simp only [pow_one] at hj
  simp only [directGap, gapMoment, Real.rpow_one, Real.rpow_two, cost]
  exact posterior_square_le h₀ hi hj (hg' 2)

private theorem interaction {B T D K G : ℝ} (hB : 1 ≤ B) (hT : T = Real.log B)
    (ht : 1 ≤ T) (hd : D ∈ Ico (0 : ℝ) 1) (hk : K ≤ T / 2 + Real.exp (1 / 2) + G) :
    T * ((1 + 2*K + T) * D) ≤ (16 + 2 * Real.exp (1/2)) * (B * D) + G ^ 2 := by
  have hp := zero_lt_one.trans_le hB
  have h₀ := zero_le_one.trans ht
  have hu : T ≤ B := hT.le.trans ((Real.log_le_sub_one_of_pos hp).trans
    (sub_le_self _ zero_le_one))
  have hh : T ^ 2 ≤ 4 * B := by
    have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hp)
    rw [Real.log_sqrt hp.le, ← hT] at he
    have hl := pow_le_pow_left₀ h₀ (by linarith : T ≤ 2 * Real.sqrt B) 2
    rwa [mul_pow, Real.sq_sqrt hp.le, show (2 : ℝ)^2 = 4 by norm_num] at hl
  have hb' := mul_le_mul_of_nonneg_right hu hd.1
  have hh' := mul_le_mul_of_nonneg_right hh hd.1
  have hd' : (T*D)^2 ≤ 4 * (B*D) := by
    rw [mul_pow]
    linarith only [hh', mul_le_mul_of_nonneg_left (sq_le hd.1 hd.2.le) (sq_nonneg T)]
  linarith only [hd', hh', hb', mul_le_mul_of_nonneg_right hb' (Real.exp_pos (1/2)).le,
    mul_le_mul_of_nonneg_right hk (mul_nonneg h₀ hd.1), sq_nonneg (T*D - G), mul_nonneg hp.le hd.1]

variable (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q)
  (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include hν hb ha

theorem mean_gap_square :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
      (reference n).expect (fun a => (Real.log n * directGap ν b n a) ^ 2) ≤ M := by
  have h := joint_moment_upper (f := id) ShiftedQuadratic.square_exponents (by norm_num)
    measurableSet_Icc isCompact_Icc.measure_lt_top.ne measurable_id hν hb
    (fun _ hw => abs_le.mpr hw) ha (le_refl 0) (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨M, hM, ht⟩ := h
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht, log_n_atTop.eventually (eventually_gt_atTop 0)] with n hn hl
  have he : (reference n).expect (gapMoment volume ProductModel.unitInterval id ν b 2 n) ≤
      M * ((Real.log n) ^ 2)⁻¹ := by
    rw [show ((Real.log n)^2)⁻¹ = Real.log n ^ (-(2 : ℝ)) by
      rw [Real.rpow_neg hl.le, Real.rpow_two]]
    simpa only [jointMoment, productCost, Real.rpow_zero, one_mul, momentScale, neg_zero,
      gapMoment, ProductModel.unitInterval] using hn
  simp_rw [mul_pow]
  rw [ProbDist.expect_const_mul]
  refine (mul_le_mul_of_nonneg_left (((reference n).expect_mono (directGap_square hb ha)).trans he)
    (sq_nonneg _)).trans_eq ?_
  field_simp

/-- A bound on the error in the increment, with the leading term
factored out. No growth condition on the odds is needed. -/
theorem increment_error :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ ρ ≥ (0 : ℝ),
      let T := logInfo b n
      let u := price ρ T
      (reference n).expect (fun a => |averaged ν ρ n a - fullDirect ν n a - u|) ≤ u * (C / T) := by
  obtain ⟨A, hA, ht⟩ := HasLeading.scaled (latent_leading hν hb ha) hb
  obtain ⟨B, hB, _, _, hu⟩ := endpoint_mean_upper
  obtain ⟨C, hC, hc⟩ := mean_gap_square hν hb ha
  let D := 16 + 2 * Real.exp (1/2)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A + (D*B + C), by positivity, ?_⟩
  filter_upwards [ht, (logInfo_atTop hb).eventually (eventually_ge_atTop 1),
    (endpoint_atTop hb).eventually (eventually_gt_atTop 1), hc, eventually_ge_atTop 1,
    logSize_atTop.eventually (eventually_ge_atTop 4)] with n he hT hp hg hn hl
  intro ρ hρ T u
  have hs := support_speeds hb ha
  have h₀ := (hu b hb n hn hl hp (fun _ => ν) (fun _ => inferInstance) (fun _ => ha)).1
  have h₁ (a : Row n) :
      |averaged ν ρ n a - fullDirect ν n a - u| ≤ u * (|T * fullLatent ν n a - 1| +
        (1 + 2 * bayesFactor ν n a + T) * fullDirect ν n a) := by
    rw [direct_model hs, latent_model hs]
    exact ProductModel.increment_bound (continuous_blend ν a) (blend_pos hs a)
      hρ (zero_le_one.trans hT)
  have h₂ (a : Row n) := interaction hp.le (show T = _ from rfl)
    hT (normal_costs hs a).2.1 (factor_upper hb ha hn a)
  have hi := (reference n).expect_mono h₂
  simp only [ProbDist.expect_const_mul, ProbDist.expect_add] at hi
  have hB' := zero_lt_one.trans hp
  have hd := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₀ hB'.le).trans_eq
    (show endpointStrength b n * (B / endpointStrength b n) = B by field_simp)) hD.le
  refine ((reference n).expect_mono h₁).trans ?_
  rw [ProbDist.expect_const_mul, ProbDist.expect_add, add_div]
  refine mul_le_mul_of_nonneg_left (add_le_add he ?_) (ProductModel.price_mem hρ hT).1
  rw [le_div_iff₀ (zero_lt_one.trans_le hT), mul_comm]
  exact hi.trans (add_le_add hd hg)

end Rati.SLT.DiscountProbe.Ages
