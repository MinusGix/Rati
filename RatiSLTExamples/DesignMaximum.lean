/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.DesignRadius

/-! # A price-independent criterion for the entire population family

The design radius only uses the chosen prior and the
experiment. Its reciprocal sets a critical value of one
plus price. At zero radius the last condition is automatic.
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

theorem designRatio_error (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hc : ∀ᶠ n in atTop, 0 ≤ C n)
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => radiusRatio S (P n) n (C n) - designRatio S (P n) n (C n))
      atTop (𝓝 0) := by
  obtain ⟨k, _, h⟩ := designRadius_error hi
  have hh := (ht.div_const k).sqrt
  rw [zero_div, sqrt_zero] at hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc,
    ht.eventually (ge_mem_nhds zero_lt_one)] with n hn hc' ht'
  rw [sub_zero, Real.norm_eq_abs]
  exact h n hn _ _ hc' ht'

theorem maximum_design_iff (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    Tendsto (fun n => posteriorMaximum S (P n) n (C n)) atTop (𝓝 0) ↔
    (∀ᶠ n in atTop, (P n).val < 1) ∧
      Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) ∧
      Tendsto (fun n => max (designRatio S (P n) n (C n) - 1) 0) atTop (𝓝 0) := by
  rw [posterior_maximum_iff hi hs P hc]
  apply and_congr_right'
  apply and_congr_right
  intro ht
  have h := shift_proxy hc (designRatio_error hi hs P (hc.mono fun _ h => zero_le_two.trans h) ht)
  constructor
  · intro hg
    have he := (hg.sub h).div_const 4
    rw [sub_zero, zero_div] at he
    refine he.congr fun n => ?_
    simp only [sub_sub_cancel, excessCost]
    ring
  intro he
  have hg := h.add (he.const_mul 4)
  simpa only [excessCost, sub_add_cancel, mul_zero, add_zero] using hg

theorem maximum_design (hi : BoundedInfo S) (hs : Pooled S 1)
    (P : ℕ → unitInterval) (hp : ∀ᶠ n in atTop, (P n).val < 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (he : ∀ᶠ n in atTop, Switch.divergence (contaminationLaw S n) (priceRadius S (P n) n (C n)) =
      switchLog (P n) (S.exposure n) (C n))
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => √(posteriorMaximum S (P n) n (C n)) -
      √(excessCost (designRatio S (P n) n (C n)))) atTop (𝓝 0) :=
  maximum_proxy hi hs P hp hc he ht
    (designRatio_error hi hs P (hc.mono fun _ h => zero_le_two.trans h) ht)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
