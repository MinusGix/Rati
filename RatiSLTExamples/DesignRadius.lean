/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MaximumApproximation
import RatiSLT.RadiusChange

/-! # A critical radius determined before setting the price

Freeze the prior budget at one resolution. The resulting
radius uses the record design and the atom mass alone.
Even a capped radius is allowed in this comparison.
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

def designOdds (p : unitInterval) (B : ℝ) := p.val / (1 - p.val) * √B

def designBudget (p : unitInterval) (B : ℝ) := log (1 + designOdds p B)

def designRadius (S : Schedule) (p : unitInterval) (n : ℕ) :=
  Switch.radius (contaminationLaw S n) (designBudget p (S.exposure n))

def designRatio (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  (1 + c) * (designRadius S p n).val

theorem designOdds_nonneg (p : unitInterval) (B : ℝ) : 0 ≤ designOdds p B :=
  mul_nonneg (div_nonneg p.property.1 (sub_nonneg.mpr p.property.2)) (sqrt_nonneg _)

theorem designBudget_nonneg (p : unitInterval) (B : ℝ) : 0 ≤ designBudget p B :=
  log_nonneg (le_add_of_nonneg_right (designOdds_nonneg _ _))

theorem designRadius_spec (hi : BoundedInfo S) (p : unitInterval) (n : ℕ) :
    AtRadius (contaminationLaw S n) (designBudget p (S.exposure n)) (designRadius S p n) := by
  obtain ⟨_, _, _, _, h⟩ := contamination_geometry hi
  exact (h n).radius_spec (designBudget_nonneg _ _)

theorem switchLog_design (p : unitInterval) (hb : 0 < B) (hc : 0 ≤ c) :
    switchLog p B c = log (1 + designOdds p B / resolutionCost B c) := by
  unfold switchLog designOdds resolutionCost switchUnit
  congr 2
  rcases p.property.2.lt_or_eq with hp|hp
  · have := sub_pos.mpr hp
    field_simp
    rw [sq_sqrt hb.le]
  simp [hp]

theorem designBudget_error (p : unitInterval) (hb : 0 < B) (hc : 0 ≤ c)
    (ht : resolutionCost B c ≤ 1) :
    switchLog p B c - designBudget p B ∈ Icc (0 : ℝ) (1 / resolutionCost B c) := by
  rw [switchLog_design p hb hc]
  exact budget_change (designOdds_nonneg p B) (by unfold resolutionCost; positivity) ht

theorem designRadius_error (hi : BoundedInfo S) :
    ∃ k > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ), 0 ≤ c →
      resolutionCost (S.exposure n) c ≤ 1 →
      |radiusRatio S p n c - designRatio S p n c| ≤ √(resolutionCost (S.exposure n) c / k) := by
  obtain ⟨k, hk, _, _, h⟩ := contamination_geometry hi
  refine ⟨k, hk, fun n hn p c hc ht => ?_⟩
  exact (h n).prior_radius hn hk (priceRadius_spec hi p n hc) (designRadius_spec hi p n)
    (by positivity) (designBudget_error p hn hc ht)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
