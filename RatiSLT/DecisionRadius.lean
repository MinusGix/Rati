/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScalarEstimation
import RatiSLT.PanelPosterior

/-! # The largest uncertainty left by a list of moments

Fix moments of orders below k. The best report under squared loss
is the midpoint of the extreme possible decisions. The radius below
is the largest half-width across realizable moment vectors.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {π : Measure W} [IsProbabilityMeasure π]
    {g : W → ℝ}
open Experiments

theorem bayesLoss_le_minimaxMSE {Y : Type*} [Fintype Y]
    (P : LawFamily W Y) (hg : BoundedReport g) :
    P.bayesLoss π g ≤ minimaxMSE P.law g := by
  obtain ⟨_, _, hm⟩ := hg.bound
  refine le_minimaxMSE hm (fun f b hb => (P.bayesLoss_le hg f).trans ?_)
  rw [P.squareLoss_eq]
  exact (integral_mono (P.riskAt_integrable hg f) (integrable_const b) hb).trans_eq (by simp)

end Rati.SLT.LawFamily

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

def halfGaps (k : ℕ) (g : Population → ℝ) :=
  {d : ℝ | ∃ μ ν, MatchBelow k μ ν ∧ d = (g ν - g μ) / 2}

def decisionRadius (k : ℕ) (g : Population → ℝ) := sSup (halfGaps k g)

theorem MatchBelow.closed (k : ℕ) :
    IsClosed {p : Population × Population | MatchBelow k p.1 p.2} := by
  simp only [MatchBelow, ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_moment j).comp continuous_fst)
      ((continuous_moment j).comp continuous_snd)

theorem decisionRadius_greatest (k : ℕ) (hg : Continuous g) :
    IsGreatest (halfGaps k g) (decisionRadius k g) := by
  let f := fun p : Population × Population => (g p.2 - g p.1) / 2
  have hc : Continuous f :=
    ((hg.comp continuous_snd).sub (hg.comp continuous_fst)).div_const _
  obtain ⟨p, hp, hm⟩ := (MatchBelow.closed k).isCompact.exists_isMaxOn
    ⟨(neutral, neutral), fun _ _ => rfl⟩ hc.continuousOn
  have he : IsGreatest (halfGaps k g) (f p) := by
    refine ⟨⟨p.1, p.2, hp, rfl⟩, ?_⟩
    rintro _ ⟨μ, ν, ha, rfl⟩
    exact hm (show (μ, ν) ∈ {q | MatchBelow k q.1 q.2} from ha)
  rwa [decisionRadius, he.csSup_eq]

theorem decisionRadius_attained (k : ℕ) (hg : Continuous g) :
    ∃ μ ν, MatchBelow k μ ν ∧ decisionRadius k g = (g ν - g μ) / 2 :=
  (decisionRadius_greatest k hg).1

theorem decisionRadius_nonneg (k : ℕ) (hg : Continuous g) : 0 ≤ decisionRadius k g :=
  (decisionRadius_greatest k hg).2 ⟨neutral, neutral, fun _ _ => rfl, by simp⟩

theorem MatchBelow.le_radius (ha : MatchBelow k μ ν) (hg : Continuous g) :
    (g ν - g μ) / 2 ≤ decisionRadius k g :=
  (decisionRadius_greatest k hg).2 ⟨μ, ν, ha, rfl⟩

theorem decisionRadius_le_iff (hg : Continuous g) :
    decisionRadius k g ≤ R ↔ ∀ μ ν, MatchBelow k μ ν → dist (g μ) (g ν) ≤ 2 * R := by
  constructor
  · intro h μ ν ha
    have hb : MatchBelow k ν μ := fun _ hj => (ha _ hj).symm
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [ha.le_radius hg, hb.le_radius hg]
  intro h
  obtain ⟨μ, ν, ha, he⟩ := decisionRadius_attained k hg
  have ht := h μ ν ha
  rw [Real.dist_eq, abs_le] at ht
  linarith

theorem decisionRadius_zero_iff (hg : Continuous g) :
    decisionRadius k g = 0 ↔ ∀ μ ν, MatchBelow k μ ν → g μ = g ν := by
  have he : decisionRadius k g = 0 ↔ decisionRadius k g ≤ 0 :=
    ⟨fun h => h.le, fun h => le_antisymm h (decisionRadius_nonneg k hg)⟩
  rw [he, decisionRadius_le_iff hg]
  simp

/-- A fixed infimum of worst-case risks at each stage. -/
def Schedule.minimax (S : Schedule) (g : Population → ℝ) (i : ℕ) :=
  minimaxMSE (S.experiments i) g

theorem minimax_nonneg (S : Schedule) (hg : Continuous g) (i : ℕ) :
    0 ≤ S.minimax g i := by
  let π := Measure.dirac neutral
  exact ((S.family i).bayesLoss_nonneg π g).trans
    ((S.family i).bayesLoss_le_minimaxMSE (.of_continuous hg))

theorem minimax_upper (hs : Vanishing S) (hg : Continuous g)
    (ha : ∀ j, 0 < j → j < k → Available S j) (hb : decisionRadius k g ^ 2 < b) :
    ∀ᶠ i in atTop, S.minimax g i ≤ b := by
  have : Nonempty Population := ⟨neutral⟩
  let I := {j : ℕ // 0 < j ∧ j < k}
  refine minimaxMSE_of_tests (g := fun j : I => moment j.val) (fun j => continuous_moment _)
    (fun j => (available_iff_estimable_moment hs j.property.1).mp
      (ha _ j.property.1 j.property.2)) hg ?_ (decisionRadius_nonneg k hg) hb
  intro μ ν he
  apply (decisionRadius_le_iff hg).mp le_rfl
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · rw [moment_zero, moment_zero]
  exact he ⟨j, hp, hj⟩

end Rati.SLT.DiscountProbe.FreshPanel
