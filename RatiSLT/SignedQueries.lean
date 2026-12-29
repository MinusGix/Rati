/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignedSeparation
import RatiSLT.DecodedPrior

/-! # A single table of square-cost and immediate reward choices

The extra bit compares the signed posterior mean with an offered
certain reward. All quotes are fixed in advance. A difference in
priors forces eventual disagreement on at least one fixed query.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω Ω' : Type*} {H K : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {Y : RationalSignal → ℕ → Ω' → Bool}
  {ω : Ω} {η : Ω'}
variable {g : ℝ → ℝ}
open Rati.Learning Rati.Learning.BinaryReports Rati.Learning.DominantBlocks

abbrev SignedQuery := RationalSignal × RationalSignal
abbrev RewardQuery := DecisionQuery ⊕ SignedQuery

def signedTable (H : RationalSignal → ProbePlan) (X : RationalSignal → ℕ → Ω → Bool)
    (ω : Ω) (μ : Measure ℝ) (i : SignedQuery) (n : ℕ) :=
  decide (signedPrice i.2 < (H i.1).latentReport (X i.1) ω μ id n)

def rewardTable (H : RationalSignal → ProbePlan) (X : RationalSignal → ℕ → Ω → Bool)
    (ω : Ω) (μ : Measure ℝ) : RewardQuery → ℕ → Bool :=
  Sum.elim (queryTable H X ω μ) (signedTable H X ω μ)

theorem reward_enumeration : ∃ z : ℕ → RewardQuery, Function.Surjective z := by
  have h : Nonempty RationalSignal := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨z, hz⟩ := (countable_univ (α := RewardQuery)).exists_eq_range univ_nonempty
  exact ⟨z, range_eq_univ.mp hz.symm⟩

theorem PreferenceGap.separates (h : PreferenceGap H X ω μ K Y η ν) :
    ∃ i, ∀ᶠ n in atTop, signedTable H X ω μ i n ≠ signedTable K Y η ν i n := by
  obtain ⟨a, b, ha, hab, hb, p, hh⟩ := h
  obtain ⟨q, hq⟩ := rational_query ha hab hb
  refine ⟨(q, p), ?_⟩
  filter_upwards [hh q hq] with n hn
  exact (decide_eq_false hn.1.not_gt).trans_ne
    ((by decide : false ≠ true).trans_eq (decide_eq_true hn.2).symm)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  (hm : μ ProductModel.unitInterval = 1) (hn : ν ProductModel.unitInterval = 1)
  (hx : NormalRows H X ω) (hy : NormalRows K Y η)
include hm hn hx hy

theorem reward_query_separates (hd : μ ≠ ν) :
    ∃ i, ∀ᶠ n in atTop, rewardTable H X ω μ i n ≠ rewardTable K Y η ν i n := by
  by_cases he : magnitudeLaw μ = magnitudeLaw ν
  · rcases hx.signed_separation hy hm hn he hd with hh | hh
    · obtain ⟨i, hi⟩ := hh.separates
      exact ⟨Sum.inr i, hi⟩
    obtain ⟨i, hi⟩ := hh.separates
    exact ⟨Sum.inr i, hi.mono fun _ h => h.symm⟩
  obtain ⟨i, hi⟩ := distinguishing_query hm hn hx.costs hy.costs he
  exact ⟨Sum.inl i, hi⟩

end Rati.SLT.DiscountProbe.ProbePlan
