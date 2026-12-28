/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReportComparison
import RatiSLT.PosteriorCrossing
import RatiSLT.LogRate

/-!
# Evidence measured relative to the true stream law

The reference path need not be fair, bounded, or drawn from the prior.
An inverse moment bound controls very small values of the evidence.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression DiscountProbe MeasureTheory Set

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
  {u : ℕ → ℝ} {v : W → ℕ → ℝ} {n : ℕ}

def evidenceAt (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ) : Weight :=
  fun n a => weight μ v 1 n a / truth u n a

theorem truth_pos (u : ℕ → ℝ) (a : Row n) : 0 < truth u n a := law_pos _ _

omit [IsFiniteMeasure μ] in
theorem sum_weight {g : W → ℝ} (hv : Measurable v) (hg : Integrable g μ) (n : ℕ) :
    ∑ a, weight μ v g n a = ∫ w, g w ∂μ := by
  simp only [weight]
  rw [← integral_finsetSum _ (fun a _ => weighted_integrable hv hg n a)]
  simp only [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]

theorem locality_positive (h : 0 < μ.real univ) (u : ℕ → ℝ) (hv : Measurable v) (n : ℕ) :
    0 < locality μ u v n := by
  have hs : Function.support (taper u v n) = univ :=
    eq_univ_of_forall fun w => (taper_pos _ _ _ w).ne'
  rw [locality, integral_pos_iff_support_of_nonneg (fun w => (taper_pos _ _ _ w).le)
    (taper_integrable u hv n), hs]
  exact (ENNReal.toReal_pos_iff.mp h).1

theorem locality_le (u : ℕ → ℝ) (hv : Measurable v) (n : ℕ) :
    locality μ u v n ≤ μ.real univ := by
  refine (integral_mono (taper_integrable u hv n) (integrable_const (1 : ℝ))
    (fun w => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (distance_nonneg u v n w)))).trans_eq ?_
  simp

theorem base_positive (h : 0 < μ.real univ) (hv : Measurable v) (a : Row n) :
    0 < weight μ v 1 n a := by
  simpa only [weight, Pi.one_apply, one_mul] using likelihood_positive h hv a

theorem evidence_pos (h : 0 < μ.real univ) (u : ℕ → ℝ) (hv : Measurable v) (a : Row n) :
    0 < evidenceAt μ u v n a := div_pos (base_positive h hv a) (truth_pos _ _)

theorem evidence_inverse (hv : Measurable v) (hl : 0 < locality μ u v n) :
    (truth u n).expect (fun a => locality μ u v n / evidenceAt μ u v n a) ≤ 1 := by
  have hμ := hl.trans_le (locality_le u hv n)
  have hs : ∑ a, reflected μ u v n n a = locality μ u v n :=
    sum_weight (mirror_measurable _ hv) (taper_integrable u hv n) _
  rw [← mul_le_mul_iff_right₀ hl, mul_one, ProbDist.expect, Finset.mul_sum]
  refine le_trans (b := ∑ a, reflected μ u v n n a) (Finset.sum_le_sum fun a _ => ?_) hs.le
  rw [evidenceAt]
  have ht := truth_pos u a
  have hp := base_positive hμ hv a
  field_simp
  linarith only [mirror_lower (μ := μ) u hv (le_refl n) a]

end Rati.SLT.BinaryEvidence
