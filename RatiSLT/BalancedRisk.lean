/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryThreshold
import Rati.Learning.BalancedPair

/-!
# The finite-sample regret of a binary decision

An equal-weight prior on two truths suffices within a universal
factor of eight. The upper bound is realized by a single deterministic
rule. The constants are independent of the menu and the panel.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Experiments Panels

variable {I W : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ}
    [TopologicalSpace W] [MeasurableSpace W] [CompactSpace W] [Nonempty W]
    {M : Mixtures W} {P : LawFamily W (Panels.Data N Y)} {u : W → Bool → ℝ}

theorem balanced_prior [MeasurableSingletonClass W]
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    ∃ z : Bool → W, ∀ d, balancedMargin N p (payoffGap u true false) / 8 ≤
      P.policyRisk (listPrior z : Measure W) (actionRegret u) d := by
  obtain ⟨x, y, h⟩ := balanced_lower N hp ha hg hm
  refine ⟨fun b => if b then x else y, fun d => ?_⟩
  rw [policyRisk, listPrior_integral, Fintype.card_bool, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat, he]
  linarith only [h d]

variable [OpensMeasurableSpace W]

theorem balanced_upper
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    P.worstRisk (actionRegret u) ≤ balancedMargin N p (payoffGap u true false) := by
  obtain ⟨d, _, hd⟩ := balanced_rule N hp ha hg hm
  refine P.worstRisk_le_policy (d := d)
    (BoundedLoss.of_continuous (binary_regret_continuous hg) (actionRegret_nonneg u)) ?_
  rw [he]
  exact hd

theorem opposition_upper_sqrt
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    P.worstRisk (actionRegret u) ≤ Real.sqrt 2 * opposition N p (payoffGap u true false) :=
  (balanced_upper he hp ha hg hm).trans (balanced_le_opposition N hp ha
    hg hm)

variable [MeasurableSingletonClass W]

theorem balanced_bounds
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    balancedMargin N p (payoffGap u true false) / 8 ≤ P.worstRisk (actionRegret u) ∧
      P.worstRisk (actionRegret u) ≤ balancedMargin N p (payoffGap u true false) := by
  obtain ⟨z, hz⟩ := balanced_prior he hp ha hg hm
  exact ⟨(hz _).trans (P.le_worstRisk (BoundedLoss.of_continuous
      (binary_regret_continuous hg) (actionRegret_nonneg u)) (listPrior z : Measure W)),
    balanced_upper he hp ha hg hm⟩

theorem balanced_comparison
    (he : P.law = Panels.joint N p) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    ∃ z : Bool → W, ∀ π : Measure W, IsProbabilityMeasure π →
      P.optimalRisk π (actionRegret u) ≤
        8 * P.optimalRisk (listPrior z : Measure W) (actionRegret u) := by
  obtain ⟨z, hz⟩ := balanced_prior he hp ha hg hm
  refine ⟨z, fun π _ => (P.le_worstRisk (BoundedLoss.of_continuous
      (binary_regret_continuous hg) (actionRegret_nonneg u)) π).trans ?_⟩
  refine (balanced_upper he hp ha hg hm).trans ?_
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  exact hz _

theorem balanced_near_optimal (he : P.law = Panels.joint N p)
    (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    ∃ d : Data N Y → Bool, IsThreshold N d ∧
      ∀ x, (P.law x).expect (fun w => actionRegret u x (d w)) ≤
        8 * P.worstRisk (actionRegret u) := by
  obtain ⟨d, ht, hd⟩ := balanced_rule N hp ha hg hm
  refine ⟨d, ht, fun x => ?_⟩
  rw [he]
  linarith only [(balanced_bounds he hp ha hg hm).1, hd x]

end Rati.SLT.LawFamily
