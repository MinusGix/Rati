/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MenuRisk
import Rati.Learning.BinaryModulus
import Rati.Learning.ThresholdLoss

/-! # A decision lower bound from two opposed truths

The magnitude of a payoff gap only matters insofar as the
experiment can fail to distinguish it from an opposite gap.
This lower bound needs no affinity of payoffs or probabilities.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter Experiments Panels
open scoped ENNReal Topology

variable {I W : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
    [TopologicalSpace W] [MeasurableSpace W] [CompactSpace W] [Nonempty W]
    {M : Mixtures W} {P : LawFamily W (Panels.Data N Y)}
variable {u : W → Bool → ℝ} {r : ℝ}

theorem opposition_prior_of_gap [MeasurableSingletonClass W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p)
    (hu : Continuous (payoffGap u true false)) :
    ∃ z : Bool → W, ∀ d, opposition N p (payoffGap u true false) ≤
      8 * P.policyRisk (listPrior z : Measure W) (actionRegret u) d := by
  let g := payoffGap u true false
  obtain ⟨v, w, h, hs⟩ := opposition_attained N hp hu
  let z (b : Bool) := if b then v else w
  have hn := actionRegret_nonneg u
  have hh (b) : stake g v w ≤ actionRegret u v b + actionRegret u w b := by
    refine max_le (add_nonneg (hn v b) (hn w b)) ?_
    cases b
    · exact (min_le_left _ _).trans
        ((sub_le_sub_right (Rati.Math.le_finMax (u v) true) (u v false)).trans
          (le_add_of_nonneg_right (hn w false)))
    refine (min_le_right _ _).trans ?_
    rw [show -g w = u w false - u w true by exact neg_sub _ _]
    exact (sub_le_sub_right (Rati.Math.le_finMax (u w) false) _).trans
      (le_add_of_nonneg_left (hn v true))
  refine ⟨z, fun d => ?_⟩
  have h₁ : 1 / 4 ≤ 1 - tvDist (P.law v) (P.law w) := by rw [he]; exact Panels.overlap h
  have h₂ := P.prior_two_point (v := v) (w := w) hn hh d
  rw [hs]
  unfold z
  change stake g v w ≤ _
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ stake g v w from le_max_left _ _)]

theorem opposition_lower_of_gap [MeasurableSingletonClass W] [OpensMeasurableSpace W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p)
    (hu : Continuous (payoffGap u true false)) :
    opposition N p (payoffGap u true false) ≤ 8 * P.worstRisk (actionRegret u) := by
  obtain ⟨z, hz⟩ := opposition_prior_of_gap he hp hu
  exact (hz _).trans (mul_le_mul_of_nonneg_left
    (P.le_worstRisk
      (BoundedLoss.of_continuous (binary_regret_continuous hu) (actionRegret_nonneg u))
      (listPrior z : Measure W)) (by norm_num))

theorem opposition_prior [MeasurableSingletonClass W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p)
    (hu : ∀ a, Continuous (fun w => u w a)) :
    ∃ z : Bool → W, ∀ d, opposition N p (payoffGap u true false) ≤
      8 * P.policyRisk (listPrior z : Measure W) (actionRegret u) d :=
  opposition_prior_of_gap he hp (payoffGap_continuous hu _ _)

theorem opposition_lower [MeasurableSingletonClass W] [OpensMeasurableSpace W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p)
    (hu : ∀ a, Continuous (fun w => u w a)) :
    opposition N p (payoffGap u true false) ≤ 8 * P.worstRisk (actionRegret u) :=
  opposition_lower_of_gap he hp (payoffGap_continuous hu _ _)

end Rati.SLT.LawFamily
