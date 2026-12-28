/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductMixture
import RatiSLTExamples.HistoryConstants

/-!
# Uniform errors for shrinking model priors

The direct model has prior odds 1 to ρ against the latent model.
Set a = ρ/(2 + ρ log B). The errors in the direct model probability
and in the model-averaged cost are bounded in mean by C a and
C (1/B + a/log B), respectively. The constants work for all ρ ≥ 0.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence Rati.Learning
open ProductModel (price share)
open scoped Topology

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {b p q : ℝ}

def logInfo (b : ℝ) (n : ℕ) := Real.log (endpointStrength b n)

theorem logInfo_atTop (hb : b ≤ 1 / 2) : Tendsto (logInfo b) atTop atTop :=
  Real.tendsto_log_atTop.comp (endpoint_atTop hb)

theorem HasLeading.scaled {Y : Weight} {c : ℝ} (h : HasLeading b Y c) (hb : b ≤ 1 / 2) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
      (reference n).expect (fun a => |logInfo b n * Y n a - c|) ≤ M / logInfo b n := by
  obtain ⟨M, hM, ht⟩ := h
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht, (logInfo_atTop hb).eventually (eventually_gt_atTop 0)] with n hn hp
  have he (a : Row n) : |logInfo b n * Y n a - c| =
      logInfo b n * |Y n a - c / logInfo b n| := by
    rw [show logInfo b n * Y n a - c = logInfo b n * (Y n a - c / logInfo b n) by
      field_simp, abs_mul, abs_of_pos hp]
  simp_rw [he]
  rw [ProbDist.expect_const_mul]
  refine (mul_le_mul_of_nonneg_left hn hp.le).trans_eq ?_
  change logInfo b n * (M / logInfo b n ^ 2) = _
  field_simp

variable (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q)
  (hb : b ≤ 1 / 2) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b)

include hν hb ha

theorem uniform_mixture_error :
    ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ ρ ≥ (0 : ℝ),
      let T := logInfo b n
      let u := price ρ T
      (reference n).expect (fullDirect ν n) ≤ C / endpointStrength b n ∧
      (reference n).expect (fun a => |modelProb ν ρ n a - share ρ T|) ≤ C * u ∧
      (reference n).expect (fun a => |averaged ν ρ n a - u|) ≤
        C / endpointStrength b n + u * (C / T) := by
  obtain ⟨C, hC, _, _, hu⟩ := endpoint_mean_upper
  obtain ⟨D, hD, hd⟩ := bayes_factor_mean hν hb ha
  obtain ⟨M, hM, ht⟩ := HasLeading.scaled (latent_leading hν hb ha) hb
  have hs := support_speeds hb ha
  let K := C + D + M
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K, hk, ?_⟩
  filter_upwards [hd, ht, (endpoint_atTop hb).eventually (eventually_gt_atTop 1),
    (logInfo_atTop hb).eventually (eventually_ge_atTop 1), eventually_ge_atTop 1,
    logSize_atTop.eventually (eventually_ge_atTop 4)] with n hn he hB hT hn' hl
  intro ρ hρ T u
  have hp : 0 ≤ u := (ProductModel.price_mem hρ hT).1
  have hd' : (reference n).expect (fullDirect ν n) ≤ K / endpointStrength b n :=
    (hu b hb n hn' hl hB (fun _ => ν) (fun _ => inferInstance) (fun _ => ha)).1.trans
      (div_le_div_of_nonneg_right (by unfold K; linarith) (zero_lt_one.trans hB).le)
  refine ⟨hd', ?_, ?_⟩
  · have h := (reference n).expect_mono fun a => ProductModel.share_bound
      (continuous_blend ν a) (blend_pos hs a) hρ (zero_le_one.trans hT)
    rw [ProbDist.expect_const_mul] at h
    refine h.trans ?_
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hn.trans (by unfold K; linarith)) hp
  · have h (a : Row n) : |averaged ν ρ n a - u| ≤
        fullDirect ν n a + u * |T * fullLatent ν n a - 1| := by
      rw [direct_model hs, latent_model hs]
      exact ProductModel.price_bound (continuous_blend ν a) (blend_pos hs a) hρ hT
    refine ((reference n).expect_mono h).trans ?_
    rw [ProbDist.expect_add, ProbDist.expect_const_mul]
    exact add_le_add hd' (mul_le_mul_of_nonneg_left (he.trans (div_le_div_of_nonneg_right
      (by unfold K; linarith) (zero_le_one.trans hT))) hp)

end Rati.SLT.DiscountProbe.Ages
