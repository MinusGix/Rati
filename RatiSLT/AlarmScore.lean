/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WeightedLikelihood

/-! # A lower bound on the score forced by a low decision

If the score were too small, the derivative of the weighted
likelihood would lie below a positive multiple of the signed
posterior gain density. Integration then rules out a low action.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology
open LikelihoodOrder

variable {I : Type*} [Fintype I] {r : I → ℝ} {s t z w J R Q F ε : ℝ}
    {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ} {B U : ℝ} {f : A → Bool}

theorem slope_tangent (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hw : 0 < w)
    (he : z + 2 * R + 1 / w ≤ (Q - R * z) * w) :
    ∃ k > (0 : ℝ), ∀ s : ℝ, 0 ≤ s →
      1 + (z + 2 * R) * s - (Q - R * z) * s ^ 2 ≤ k * (w - s) := by
  have ht : 0 ≤ Q - R * z := by
    by_contra! hh
    have hz : z ≤ 0 := by linarith only [he, mul_neg_of_neg_of_pos hh hw, hR,
      (show 0 < 1 / w by positivity)]
    exact hh.not_ge (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hR hz).trans hQ))
  refine ⟨1 / w + (Q - R * z) * w, by positivity, fun s hs => ?_⟩
  linarith only [mul_le_mul_of_nonneg_right he hs, mul_nonneg ht (sq_nonneg (s - w)),
    one_div_mul_cancel hw.ne']

theorem alarm_score (hr : ∀ i, -1 < r i) (hR : 0 ≤ R) (hb : ∀ i, r i ≤ R) (hw : 0 < w)
    (hm : (∫ s in (0 : ℝ)..1, (w - s) * exp (sampleLog r s)) ≤ 0) :
    (observedInfo r - R * sampleScore r) * w < sampleScore r + 2 * R + 1 / w := by
  by_contra! he
  obtain ⟨k, hk, hh⟩ := slope_tangent (observedInfo_nonneg r) hR hw he
  have hl := sampleLog_continuous hr
  have hi : IntervalIntegrable (fun s => k * ((w - s) * exp (sampleLog r s))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    fun_prop
  have ht := intervalIntegral.integral_mono_on zero_le_one (weighted_integrable hr R) hi
    (fun s hs => (weightedSlope_le hr hb hs).trans ((mul_le_mul_of_nonneg_right (hh s hs.1)
      (exp_pos _).le).trans_eq (mul_assoc _ _ _)))
  rw [intervalIntegral.integral_const_mul] at ht
  exact (weighted_integral hr hR).not_ge (ht.trans (mul_nonpos_of_nonneg_of_nonpos hk.le hm))

theorem alarm_constraint (hr : ∀ i, -1 < r i) (hR : 0 ≤ R) (hb : ∀ i, r i ≤ R)
    (hw : 0 < w) (hm : (∫ s in (0 : ℝ)..1, (w - s) * exp (sampleLog r s)) ≤ 0) :
    w ^ 2 * observedInfo r ≤ (1 + w * R) * (w * sampleScore r) + 2 * w * R + 1 := by
  linarith only [mul_lt_mul_of_pos_left (alarm_score hr hR hb hw hm) hw, one_div_mul_cancel hw.ne']

end Rati.SLT.Switch
