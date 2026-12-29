/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportOrders
import RatiSLT.RetainedActions

/-!
# The action content of one fixed table

All dates, panel sizes and links are shared. A table with both
terms matches fully adaptive local surveys. Tables that see only
one parity have their own exact decision criterion.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {Q : Question}
    {B : Type*} [Fintype B] [Nonempty B] {ℓ : Population → B → ℝ}
    {ρ : Measure Population} [IsProbabilityMeasure ρ]

omit [Fintype B] in
theorem table_action_iff [Finite B] (hs : Vanishing (design N d))
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a) :
    (∃ R, ActsUniformly (accumulated (survey L d Q)) ℓ R) ↔
      CommonActionOn (orderFeatures (Recorded L d Q)) ℓ univ :=
  (recorded_actions hs).uniform_iff hl hn

theorem table_polynomial_regret (hs : Vanishing (design N d)) (v : B → Polynomial ℝ) :
    (∃ R, ActsUniformly (accumulated (survey L d Q)) (actionRegret (polynomialUtility v)) R) ↔
      ∀ k, RelevantDegree v k → Cumulative L d k ∧ Visible Q k :=
  (recorded_actions hs).polynomial_regret (Recorded.lower hs) v

omit [Fintype B] in
theorem mixed.action_iff [Finite B] (hm : mixed Q) (hs : Vanishing (design N d))
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a) :
    HistoryActs (design N d) L ℓ ↔ ∃ R, ActsUniformly (accumulated (survey L d Q)) ℓ R :=
  (hm.covers hs).action_feedback_iff hs hl hn

theorem mixed.prior_action_iff (hm : mixed Q) (hs : Vanishing (design N d))
    (hl : BoundedLoss ℓ) :
    SmallActionRisk (design N d) L ρ ℓ ↔ LearnsActions (archive L d Q) ρ ℓ :=
  (hm.covers hs).prior_action_iff hs hl

omit [Fintype B] in
theorem gate_raw_actions [Finite B] (hs : Vanishing (design N d))
    (ht : ∀ i, BinaryLink.total (L i) = N i)
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a) :
    (∃ R, ActsUniformly (accumulated (survey L d (Channel.ofDet gate))) ℓ R) ↔
      ∃ R, ActsUniformly (design N d).pooled ℓ R :=
  full_retained_action_iff hs ht (gate_mixed.covers hs) hl hn

theorem gate_raw_prior_actions (hs : Vanishing (design N d))
    (ht : ∀ i, BinaryLink.total (L i) = N i) (hl : BoundedLoss ℓ) :
    LearnsActions (archive L d (Channel.ofDet gate)) ρ ℓ ↔
      LearnsActions (design N d).pooledFamily ρ ℓ :=
  full_retained_prior_action_iff hs ht (gate_mixed.covers hs) hl

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
