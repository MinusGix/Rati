/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SegmentMinimax
import RatiSLT.MaximumRadius
import Rati.Math.CappedRates

/-! # Finite bounds on the cost of protecting the endpoint

These two inequalities hold for arbitrary endpoint stakes,
including those above the divergence at one half. The width
term is the cost of one statistical resolution.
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

def resolutionCost (B c : ℝ) := (1 + c) / √B

theorem resolutionCost_nonneg (B : ℝ) (hc : 0 ≤ c) : 0 ≤ resolutionCost B c :=
  div_nonneg (by positivity) (sqrt_nonneg _)

theorem populationShift_nonneg (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c) :
    0 ≤ populationShift S p n c :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_right _ _))

theorem maximum_price_bounds (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval), p.val < 1 →
      ∀ c, 2 ≤ c →
      populationShift S p n c ≤
        2 * (posteriorMaximum S p n c + K * resolutionCost (S.exposure n) c) ∧
      posteriorMaximum S p n c ≤
        6 * populationShift S p n c + K * resolutionCost (S.exposure n) c := by
  obtain ⟨k, hk, L, hl, hg⟩ := contamination_geometry hi
  refine ⟨4 * actionConstant k L, mul_pos (by norm_num) (actionConstant_pos _ _),
    fun n hn p hp c hc => ?_⟩
  have hc' := zero_le_two.trans hc
  have hw : 0 < switchPoint c := by unfold switchPoint; positivity
  have hf := posterior_optimal hp hn hc'
  have hx := priceRadius_spec hi p n hc'
  have ho := contamination_likelihood_order S n
  have hd : 0 ≤ 4 * (1 + c) := by positivity
  have h₁ := (hg n).maximum_lower ho hf hn hk hl hx hw
    ((switch_third hc).trans (by norm_num))
  have h₂ := (hg n).maximum_upper ho hf hn hk hl hx hw (switch_third hc)
  unfold populationShift effectiveSwitch posteriorMaximum segmentMaximum resolutionCost
  constructor
  · exact (mul_le_mul_of_nonneg_left h₁ hd).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left h₂ hd).trans_eq (by ring)

theorem resolutionCost_necessary (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (f : ∀ n, S.Retained n → Bool)
    (hr : Tendsto (fun n => segmentMaximum S n (C n) (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) := by
  obtain ⟨a, ha, hl⟩ := segment_lower hi
  have he := hr.div_const a
  rw [zero_div] at he
  apply (Rati.Math.tendsto_min_zero_iff one_pos).mp
  refine squeeze_zero' (hc.mono fun _ h => le_min zero_le_one
    (resolutionCost_nonneg _ (zero_le_two.trans h))) ?_ he
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc] with n hn h
  rw [le_div_iff₀ ha, mul_comm]
  exact hl n hn _ h _

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
