/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RetainedBits
import RatiSLT.PooledPrior

/-!
# One retained bit for every prior

The same experiment works for every prior and bounded measurable
decision that some local survey can learn in integrated squared
loss. Otherwise a single positive lower bound holds for every
horizon and policy, including feedback between panels.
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

variable {g : Population → ℝ} {ρ : Measure Population} [IsProbabilityMeasure ρ]

theorem CoversOrders.prior_iff (h : CoversOrders S L b) (hs : Vanishing S)
    (hg : BoundedReport g) :
    VanishingRisk (retainedFamily S L b) ρ g ↔
      AEDetermined ρ (orderFeatures (RetainedOrder S L)) g :=
  (h.archive hs).prior_iff hg

/-- Every procedure with a prior can choose the horizon, the policy
and the decoder. Its optimum at a given observation law is achieved
by that law's posterior mean. -/
def ArbitrarilySmall (S : Schedule) (L : Links S Y) (ρ : Measure Population)
    (g : Population → ℝ) :=
  ∀ ε > 0, ∃ (n : ℕ) (P : LawFamily Population (History (Outputs S.N Y) n)),
    Causal L S.individual n P.law ∧ P.bayesLoss ρ g < ε

theorem history_prior_floor (hs : Vanishing S) (hg : BoundedReport g)
    (hn : ¬ AEDetermined ρ (orderFeatures (RetainedOrder S L)) g) :
    ∃ c > 0, ∀ (n : ℕ) (P : LawFamily Population (History (Outputs S.N Y) n)),
      Causal L S.individual n P.law → c ≤ P.bayesLoss ρ g := by
  by_contra! h
  choose n P hP hε using fun i : ℕ => h (1 / ((i : ℝ) + 1)) (by positivity)
  have ho : OverlapWithin P (orderFeatures (RetainedOrder S L)) := by
    intro μ ν he
    obtain ⟨c, hc, ht⟩ := retained_overlap hs (L := L) (μ := μ) (ν := ν)
      fun j hj hp => he ⟨j, hj, hp⟩
    exact ⟨c, hc, fun i => ht (n i) (P i).law (hP i)⟩
  apply hn
  apply ho.determined hg
  intro ε he
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt he
  exact ⟨i, (hε i).trans hi⟩

theorem CoversOrders.prior_feedback_iff (h : CoversOrders S L b) (hs : Vanishing S)
    (hg : BoundedReport g) :
    ArbitrarilySmall S L ρ g ↔ VanishingRisk (retainedFamily S L b) ρ g := by
  constructor
  · intro ha
    apply (h.prior_iff hs hg).mpr
    by_contra hn
    obtain ⟨c, hc, ht⟩ := history_prior_floor hs hg hn
    obtain ⟨n, P, hp, hv⟩ := ha c hc
    exact hv.not_ge (ht n P hp)
  intro hv ε he
  obtain ⟨n, hn⟩ := (hv.eventually_lt_const he).exists
  exact ⟨n, retainedFamily S L b n, causal_retained b n, hn⟩

theorem full_retained_prior_iff (hs : Vanishing S) (ht : ∀ i, BinaryLink.total (L i) = S.N i)
    (h : CoversOrders S L b) (hg : BoundedReport g) :
    VanishingRisk (retainedFamily S L b) ρ g ↔ VanishingRisk S.pooledFamily ρ g := by
  have he : RetainedOrder S L = Pooled S := funext fun _ => propext (retainedOrder_full ht)
  rw [h.prior_iff hs hg, he]
  exact ((pooled_archive hs).prior_iff hg).symm

theorem universal_retained_prior (hs : Vanishing S) (L : Links S Y) :
    ∃ b : ∀ i, Row (S.m i) → Bool, ∀ ρ : Measure Population, IsProbabilityMeasure ρ →
      ∀ g : Population → ℝ, BoundedReport g →
        (ArbitrarilySmall S L ρ g ↔
          VanishingRisk (retainedFamily S L (fun i => Channel.ofDet (b i))) ρ g) := by
  obtain ⟨b, h⟩ := deterministic_cover hs L
  exact ⟨b, fun _ _ _ hg => h.prior_feedback_iff hs hg⟩

end Rati.SLT.DiscountProbe.FreshPanel
