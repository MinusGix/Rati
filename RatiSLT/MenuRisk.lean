/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GapEstimate
import Rati.Learning.MenuEstimator

/-! # Worst prior regret is comparable to the essential gap modulus

For a fixed finite affine menu the constants depend only on the
menu and model, uniformly in the experimental design. The upper
bound is achieved by a single prior-independent deterministic
rule. For the lower bound it suffices to consider one equal-weight
prior on two truths, chosen for the design.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter Experiments Panels
open scoped ENNReal Topology

variable {I W : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
    [TopologicalSpace W] [MeasurableSpace W] [CompactSpace W] [Nonempty W]
    {M : Mixtures W} {P : LawFamily W (Panels.Data N Y)}
variable {B : Type*} [Fintype B] [Nonempty B] {u : W → B → ℝ} {L : W → B → ℝ}
    {a b : B} {t r : ℝ}

omit [TopologicalSpace W] [CompactSpace W] in
theorem worstRisk_le_policy {A : Type*} [Fintype A] (Q : LawFamily W A)
    (hl : BoundedLoss L) {d : A → B}
    (h : ∀ x, (Q.law x).expect (fun w => L x (d w)) ≤ r) :
    Q.worstRisk L ≤ r := by
  obtain ⟨x⟩ := ‹Nonempty W›
  have : Nonempty (ProbabilityMeasure W) := ⟨⟨Measure.dirac x, inferInstance⟩⟩
  refine ciSup_le fun π => (Q.optimalRisk_le hl d).trans ?_
  have hi := integral_mono (Q.actionLoss_integrable (π := (π : Measure W)) hl d)
    (integrable_const _) h
  simpa only [policyRisk, integral_const, probReal_univ, one_smul] using hi

theorem menu_prior_lower [MeasurableSingletonClass W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hu : ∀ a, Continuous (fun w => u w a)) (hm : ∀ a, M.Affine (fun w => u w a))
    (ht : StableFraction M u t) :
    ∃ z : Bool → W, ∀ d,
      t * menuModulus N p u ≤ 16 * (Fintype.card B : ℝ) *
        P.policyRisk (listPrior z : Measure W) (actionRegret u) d := by
  obtain ⟨v, w, h, hh⟩ := menu_lower_pair N hp ha hu hm ht
  let z (b : Bool) := if b then v else w
  refine ⟨z, fun d => hh.trans ?_⟩
  have h₁ : 1 / 4 ≤ 1 - tvDist (P.law v) (P.law w) := by rw [he]; exact Panels.overlap h
  have h₂ := P.prior_two_point (v := v) (w := w) (r := conflict (actionRegret u) v w)
    (actionRegret_nonneg u) (fun _ => Rati.Math.finMin_le _ _) d
  have h₃ : conflict (actionRegret u) v w ≤ 8 *
      P.policyRisk (listPrior z : Measure W) (actionRegret u) d := by
    unfold z
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁
      (conflict_nonneg (actionRegret_nonneg u) v w)]
  linarith only [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) (Fintype.card B))]

variable [OpensMeasurableSpace W]

theorem menu_risk_upper (he : P.law = Panels.joint N p)
    (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hu : ∀ a, Continuous (fun w => u w a)) (hm : ∀ a, M.Affine (fun w => u w a)) :
    P.worstRisk (actionRegret u) ≤ Real.sqrt (Fintype.card B) * menuModulus N p u := by
  obtain ⟨d, hd⟩ := menu_rule N hp ha hu hm
  refine P.worstRisk_le_policy (d := d) (bounded_regret hu) ?_
  rw [he]
  exact hd

theorem menu_risk_lower [MeasurableSingletonClass W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hu : ∀ a, Continuous (fun w => u w a)) (hm : ∀ a, M.Affine (fun w => u w a))
    (ht : StableFraction M u t) :
    t * menuModulus N p u ≤ 16 * (Fintype.card B : ℝ) * P.worstRisk (actionRegret u) := by
  obtain ⟨z, hz⟩ := menu_prior_lower he hp ha hu hm ht
  exact le_trans (hz _) (mul_le_mul_of_nonneg_left
    (P.le_worstRisk (bounded_regret hu) (listPrior z : Measure W)) (by positivity))

end Rati.SLT.LawFamily
