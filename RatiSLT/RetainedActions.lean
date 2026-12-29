/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RetainedTransfer
import RatiSLT.RetainedBits
import RatiSLT.PooledPolynomial

/-!
# One survey for all finite decisions with ties

Select the questions before choosing a menu, a prior or a loss.
All statements here concern vanishing loss. There is no comparison
of the finite-sample errors of two different surveys.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k j : ℕ} {μ ν : Population}

variable {b : ∀ i, Channel (Row (S.m i)) Bool ℝ}

variable {B : Type*} [Fintype B] [Nonempty B] {ℓ : Population → B → ℝ}
    {ρ : Measure Population} [IsProbabilityMeasure ρ]

omit [Fintype B] in
theorem history_action_iff [Finite B] (hs : Vanishing S)
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a) :
    HistoryActs S L ℓ ↔ CommonActionOn (orderFeatures (RetainedOrder S L)) ℓ univ := by
  obtain ⟨_, h⟩ := deterministic_cover hs L
  exact (h.action_feedback_iff hs hl hn).trans ((h.actions hs).uniform_iff hl hn)

theorem history_action_diffuse (hs : Vanishing S)
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a)
    (hf : ¬ HistoryActs S L ℓ) :
    ∃ ρ : ProbabilityMeasure Population, NullSingletonClass (ρ : Measure Population) ∧
      ∃ c > 0, ∀ (n : ℕ) (P : LawFamily Population (History (Outputs S.N Y) n)),
        Causal L S.individual n P.law → c ≤ P.optimalRisk (ρ : Measure Population) ℓ := by
  obtain ⟨ρ, hd, he⟩ := diffuse_order_obstruction hl (mt (history_action_iff hs hl hn).mpr hf)
  exact ⟨ρ, hd, history_action_floor hs (BoundedLoss.of_continuous hl hn) he⟩

def SmallActionRisk (S : Schedule) (L : Links S Y)
    (ρ : Measure Population) (ℓ : Population → B → ℝ) :=
  ∀ ε > 0, ∃ n, ∃ P : LawFamily Population (History (Outputs S.N Y) n),
    Causal L S.individual n P.law ∧ P.optimalRisk ρ ℓ < ε

theorem CoversOrders.prior_action_iff (h : CoversOrders S L b) (hs : Vanishing S)
    (hl : BoundedLoss ℓ) :
    SmallActionRisk S L ρ ℓ ↔ LearnsActions (retainedFamily S L b) ρ ℓ := by
  constructor
  · intro ha
    apply ((h.actions hs).prior_iff hl).mpr
    by_contra hn
    obtain ⟨c, hc, ht⟩ := history_action_floor hs hl hn
    obtain ⟨n, P, hp, hv⟩ := ha c hc
    exact hv.not_ge (ht n P hp)
  intro hv ε he
  obtain ⟨n, hn⟩ := (hv.eventually_lt_const he).exists
  exact ⟨n, retainedFamily S L b n, causal_retained b n, hn⟩

theorem history_prior_action_iff (hs : Vanishing S) (hl : BoundedLoss ℓ) :
    SmallActionRisk S L ρ ℓ ↔ AECommonAction ρ (orderFeatures (RetainedOrder S L)) ℓ := by
  obtain ⟨_, h⟩ := deterministic_cover hs L
  exact (h.prior_action_iff hs hl).trans ((h.actions hs).prior_iff hl)

omit [Fintype B] in
theorem full_retained_action_iff [Finite B] (hs : Vanishing S)
    (ht : ∀ i, BinaryLink.total (L i) = S.N i) (h : CoversOrders S L b)
    (hl : ∀ a, Continuous (fun μ => ℓ μ a)) (hn : ∀ μ a, 0 ≤ ℓ μ a) :
    (∃ R, ActsUniformly (retained L S.individual b) ℓ R) ↔
      (∃ R, ActsUniformly S.pooled ℓ R) := by
  have e : RetainedOrder S L = Pooled S := funext fun _ => propext (retainedOrder_full ht)
  refine ((h.actions hs).uniform_iff hl hn).trans ?_
  rw [e]
  exact ((pooled_action_archive hs).uniform_iff hl hn).symm

theorem full_retained_prior_action_iff (hs : Vanishing S)
    (ht : ∀ i, BinaryLink.total (L i) = S.N i) (h : CoversOrders S L b) (hl : BoundedLoss ℓ) :
    LearnsActions (retainedFamily S L b) ρ ℓ ↔ LearnsActions S.pooledFamily ρ ℓ := by
  have e : RetainedOrder S L = Pooled S := funext fun _ => propext (retainedOrder_full ht)
  rw [(h.actions hs).prior_iff hl, e]
  exact ((pooled_action_archive hs).prior_iff hl).symm

theorem history_polynomial_regret (hs : Vanishing S) (v : B → Polynomial ℝ) :
    HistoryActs S L (actionRegret (polynomialUtility v)) ↔
      ∀ k, RelevantDegree v k → RetainedOrder S L k := by
  obtain ⟨_, h⟩ := deterministic_cover hs L
  have hu (a : B) : Continuous (fun μ => polynomialUtility v μ a) :=
    polynomialAverage_continuous _
  exact (h.action_feedback_iff hs (continuous_actionRegret hu) (actionRegret_nonneg _)).trans
    ((h.actions hs).polynomial_regret (fun h hj hw => h.lower hj hw.le) v)

/-- The choice of questions is independent even of the menu size. -/
theorem universal_retained_actions (hs : Vanishing S) (L : Links S Y) :
    ∃ b : ∀ i, Row (S.m i) → Bool, ∀ (B : Type*) [Fintype B] [Nonempty B],
      ∀ ℓ : Population → B → ℝ,
        ((∀ a, Continuous (fun μ => ℓ μ a)) → (∀ μ a, 0 ≤ ℓ μ a) →
          (HistoryActs S L ℓ ↔ ∃ R,
            ActsUniformly (retained L S.individual (fun i => Channel.ofDet (b i))) ℓ R)) ∧
        (∀ ρ : Measure Population, IsProbabilityMeasure ρ → BoundedLoss ℓ →
          (SmallActionRisk S L ρ ℓ ↔
            LearnsActions (retainedFamily S L (fun i => Channel.ofDet (b i))) ρ ℓ)) := by
  obtain ⟨b, h⟩ := deterministic_cover hs L
  exact ⟨b, fun _ _ _ _ => ⟨h.action_feedback_iff hs, fun _ _ => h.prior_action_iff hs⟩⟩

end Rati.SLT.DiscountProbe.FreshPanel
