/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryRisk
import Rati.Learning.BinaryRule

/-! # A design and payoff independent comparison for binary decisions

The worst Bayes regret and the best uniform regret are within
constant factors of the maximum stake among opposed close pairs.
Only the gap between the two payoffs needs to be continuous and
affine. The common level of the two payoffs can be arbitrary.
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
variable [OpensMeasurableSpace W]

theorem opposition_upper (he : P.law = Panels.joint N p)
    (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    P.worstRisk (actionRegret u) ≤ 2 * opposition N p (payoffGap u true false) := by
  obtain ⟨d, _, hd⟩ := binary_rule N hp ha hg hm
  refine P.worstRisk_le_policy (d := d)
    (BoundedLoss.of_continuous (binary_regret_continuous hg) (actionRegret_nonneg u)) ?_
  rw [he]
  exact hd

theorem opposition_bounds [MeasurableSingletonClass W] (he : P.law = Panels.joint N p)
    (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    opposition N p (payoffGap u true false) / 8 ≤ P.worstRisk (actionRegret u) ∧
    P.worstRisk (actionRegret u) ≤ 2 * opposition N p (payoffGap u true false) :=
  ⟨by linarith only [opposition_lower_of_gap he hp hg], opposition_upper he hp ha hg hm⟩

/-- A single prior with at most two atoms is simultaneously
hard for every rule, up to the same absolute factor. -/
theorem binary_hard_prior [MeasurableSingletonClass W] (he : P.law = Panels.joint N p)
    (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    ∃ z : Bool → W, ∀ d, P.worstRisk (actionRegret u) ≤
      16 * P.policyRisk (listPrior z : Measure W) (actionRegret u) d := by
  obtain ⟨z, hz⟩ := opposition_prior_of_gap he hp hg
  exact ⟨z, fun d => by linarith only [opposition_upper he hp ha hg hm, hz d]⟩

theorem binary_near_optimal [MeasurableSingletonClass W] (he : P.law = Panels.joint N p)
    (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    ∃ d : Data N Y → Bool, IsThreshold N d ∧
      ∀ x, (P.law x).expect (fun w => actionRegret u x (d w)) ≤
        16 * P.worstRisk (actionRegret u) := by
  obtain ⟨d, ht, hd⟩ := binary_rule N hp ha hg hm
  refine ⟨d, ht, fun x => ?_⟩
  rw [he]
  linarith only [opposition_lower_of_gap he hp hg, hd x]

end Rati.SLT.LawFamily
