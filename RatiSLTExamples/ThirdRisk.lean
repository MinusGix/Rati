/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelMinimax
import RatiSLT.MomentRadius
import RatiSLTExamples.PriorContrast

/-! # The sharp cost of a missing third observation

Sufficiently many people with either one or two actions yield
asymptotic minimax squared error exactly 1/16 for the third moment.
The upper bound only needs the mean.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Population → ℝ}
open Experiments
variable {R b : ℝ}

theorem third_approx (x : Signal) : |x.val ^ 3 - (3 / 4) * x.val| ≤ 1 / 4 := by
  have hx := abs_le.mp (signal_bound x)
  rw [abs_le]
  constructor
  · nlinarith only [mul_nonneg (show 0 ≤ x.val + 1 by linarith)
      (sq_nonneg (2 * x.val - 1))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (2 * x.val + 1))]

theorem third_radius (hl : 2 ≤ k) (hu : k ≤ 3) :
    decisionRadius k (moment 3) = 1 / 4 := by
  refine le_antisymm ((decisionRadius_antitone (continuous_moment _) hl).trans ?_) ?_
  · have he : Below 2 (fun x => (3 / 4) * x.val) := by
      refine ⟨![0, 3 / 4], 0, fun x => ?_⟩
      simp [Fin.sum_univ_two, power, mul_comm]
    exact mean_radius_le (continuous_power 3) he third_approx
  obtain ⟨μ, ν, ha, hm, hn⟩ := third_extremes
  have ht : MatchBelow k μ ν := fun _ h => ha _ (h.trans_le hu)
  have hd := ht.le_radius (continuous_moment 3)
  rw [hm, hn] at hd
  linarith

/-- Any schedule that can estimate the mean and eventually
sees at most two actions per person has the same limiting risk.
This allows the record length to oscillate between one and two. -/
theorem third_minimax (hs : Vanishing S) (ha : Available S 1)
    (hm : ∀ᶠ i in atTop, S.m i < 3) :
    Tendsto (S.minimax (moment 3)) atTop (𝓝 (1 / 16)) := by
  have hg := continuous_moment 3
  have he : decisionRadius 2 (moment 3) ^ 2 = 1 / 16 := by
    rw [third_radius (by decide) (by decide)]
    norm_num
  have hu : ∀ j, 0 < j → j < 2 → Available S j := by
    intro j hj hj'
    rwa [show j = 1 by omega]
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between hb
    obtain ⟨π, _, ht⟩ := third_diffuse hs hm hc'
    filter_upwards [ht] with i hi
    exact (hc.trans_le hi).trans_le ((S.family i).bayesLoss_le_minimaxMSE (.of_continuous hg))
  obtain ⟨c, hc, hc'⟩ := exists_between hb
  filter_upwards [minimax_upper hs hg hu (he.trans_lt hc)] with i hi
  exact hi.trans_lt hc'

theorem oneAction_minimax :
    Tendsto (oneAction.minimax (moment 3)) atTop (𝓝 (1 / 16)) :=
  third_minimax oneAction_vanish ⟨Eventually.of_forall fun _ => le_rfl, oneAction_enough 1⟩
    (Eventually.of_forall fun _ => (by decide : 1 < 3))

theorem twoActions_minimax :
    Tendsto (twoActions.minimax (moment 3)) atTop (𝓝 (1 / 16)) :=
  third_minimax twoActions_vanish ⟨Eventually.of_forall fun _ => (by decide : 1 ≤ 2),
    twoActions_enough 1⟩ (Eventually.of_forall fun _ => Nat.lt_succ_self 2)

end Rati.SLT.DiscountProbe.FreshPanel
