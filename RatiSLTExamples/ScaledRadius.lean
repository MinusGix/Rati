/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ScaledActionError

/-! # Expressing the radius in units of the oracle switch

Multiplication by one plus price converts the radius into
a multiple of the oracle threshold. The Fisher approximation
then has vanishing absolute error under a mild stake bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}
variable {K d q : ℝ}

def radiusRatio (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  (1 + c) * (priceRadius S p n c).val

def fisherRatio (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  (1 + c) / √(S.contaminationFisher n) * √(2 * switchLog p (S.exposure n) c)

theorem populationShift_eq (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c) :
    populationShift S p n c = 4 * max (radiusRatio S p n c - 1) 0 := by
  have he : (1 + c) * switchPoint c = 1 := mul_inv_cancel₀ (by positivity)
  rw [populationShift, effectiveSwitch, mul_assoc, mul_sub, mul_max_of_nonneg _ _ (by positivity),
    he, ← max_sub_sub_right, sub_self, radiusRatio]

theorem scaled_radius_error (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hc : ∀ᶠ n in atTop, 0 ≤ C n)
    (hu : ∀ᶠ n in atTop, switchLog (P n) (S.exposure n) (C n) ≤ K * √(S.exposure n))
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => radiusRatio S (P n) n (C n) - fisherRatio S (P n) n (C n))
      atTop (𝓝 0) := by
  obtain ⟨a, _, h⟩ := radius_fisher_bound hi K
  have ha := ht.mul_const a
  rw [zero_mul] at ha
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ha
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc, hu,
    radius_exact hi hs P hc hu]
    with n hn hc' hu' he
  have hj : 0 < S.contaminationFisher n := lt_of_lt_of_le (by positivity) (S.fisher_lower n)
  have ht' := resolution_to_fisher hn (S.fisher_lower n) hc'
  have hb := h n hn _ _ hc' he hu'
  have hx : radiusRatio S (P n) n (C n) = (1 + C n) / √(S.contaminationFisher n) *
      (√(S.contaminationFisher n) * (priceRadius S (P n) n (C n)).val) := by
    unfold radiusRatio
    field_simp
  rw [sub_zero, Real.norm_eq_abs, hx, fisherRatio, ← mul_sub, abs_mul, abs_of_nonneg ht'.1]
  exact mul_le_mul ht'.2 hb (abs_nonneg _) (resolutionCost_nonneg _ hc')

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
