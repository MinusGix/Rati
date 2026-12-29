/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SingleStage

/-! # The testing criterion at arbitrary record lengths

At one-action stages one must be able to tell the populations
apart from an odd moment. On all other nonempty stages the first
differing moment, regardless of parity, sets the order of the test.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}

/-- An odd order on which the populations differ can be tested at
the recurring one-action stages. -/
def SingleTest (S : Schedule) (μ ν : Population) : Prop :=
  ∃ j, Odd j ∧ moment j μ ≠ moment j ν ∧ SingleBudget S j

theorem Separated.odd_difference (ho : Separated S μ ν) (hs : Vanishing S)
    (hm : ∃ᶠ i in atTop, S.m i = 1) : ∃ j, Odd j ∧ moment j μ ≠ moment j ν := by
  by_contra! he
  obtain ⟨i, hi, hd, ht⟩ := (hm.and_eventually
    (hs.positive.and (ho.eventually (gt_mem_nhds zero_lt_one)))).exists
  have hh : S.experiments i μ = S.experiments i ν := by
    change ((records (S.m i) (S.d i)).population μ).iid (S.N i) =
      ((records (S.m i) (S.d i)).population ν).iid (S.N i)
    rw [hi, one_action_eq he hd.ne']
  rw [hh, tvDist_self, sub_zero] at ht
  exact lt_irrefl _ ht

theorem Separated.single_test (ho : Separated S μ ν) (hs : Vanishing S)
    (hm : ∃ᶠ i in atTop, S.m i = 1) : SingleTest S μ ν := by
  obtain ⟨k, hk, h, hn⟩ := first_odd_difference (ho.odd_difference hs hm)
  exact ⟨k, hk, hn, ho.single_budget hs h⟩

theorem SingleTest.separated (h : SingleTest S μ ν) (hs : Vanishing S)
    (hm : ∀ᶠ i in atTop, S.m i = 1) : Separated S μ ν := by
  obtain ⟨j, hj, hd, hb⟩ := h
  obtain ⟨k, hk, ha, he⟩ := first_odd_difference ⟨j, hj, hd⟩
  have hkj : k ≤ j := le_of_not_gt fun hlt => hd (ha j hlt hj)
  exact ha.separate_single hk he hs hm (hb.lower hs hkj)

theorem SingleTest.along (h : SingleTest S μ ν) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    SingleTest (S.along φ) μ ν := by
  obtain ⟨j, hj, hd, hb⟩ := h
  exact ⟨j, hj, hd, fun b => hφ.eventually (hb b)⟩

theorem single_iff (hs : Vanishing S) (hm : ∀ᶠ i in atTop, S.m i = 1)
    (hk : Odd k) (ha : MatchOddBelow k μ ν) (he : moment k μ ≠ moment k ν) :
    Separated S μ ν ↔ Tendsto (fun i => S.N i * (S.d i ^ 2) ^ k) atTop atTop := by
  constructor
  · exact fun h => tendsto_atTop.mpr fun b =>
      ((h.single_budget hs ha b).and hm).mono fun _ h => h.1 h.2
  exact fun ht => ha.separate_single hk he hs hm fun b =>
    (ht.eventually (eventually_ge_atTop b)).mono fun _ h _ => h

/-- The global budget excludes infinitely many empty stages.
If one-action stages recur, they additionally need an odd contrast.
This condition is vacuous for designs eventually giving at least
two actions per person. -/
theorem all_lengths_iff (hs : Vanishing S) (hk : 0 < k)
    (ha : MatchBelow k μ ν) (he : moment k μ ≠ moment k ν) :
    Separated S μ ν ↔ Budget S k ∧
      (Tendsto S.N atTop atTop ∨ (μ : Measure Signal) ⟂ₘ (ν : Measure Signal)) ∧
      ((∀ᶠ i in atTop, 2 ≤ S.m i) ∨ SingleTest S μ ν) := by
  constructor
  · intro ho
    have hb := ho.budget hs hk ha
    refine ⟨hb, or_iff_not_imp_right.mpr ho.people, or_iff_not_imp_left.mpr fun hn => ?_⟩
    exact ho.single_test hs (((not_eventually.mp hn).and_eventually
      (hb.positive_length hk)).mono fun i hi => by omega)
  rintro ⟨hb, hN, ht⟩
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  by_cases hm : ∀ᶠ i in atTop, 2 ≤ S.m (φ i)
  · refine ⟨id, (separated_iff (hs.along hφ) hm hk ha he).mpr ⟨hb.along hφ, ?_⟩⟩
    exact hN.imp_left fun hg => hg.comp hφ
  have ho := ht.resolve_left fun h => hm (hφ.eventually h)
  have hf : ∃ᶠ i in atTop, S.m (φ i) = 1 :=
    ((not_eventually.mp hm).and_eventually (hφ.eventually
      (hb.positive_length hk))).mono fun i hi => by omega
  obtain ⟨ψ, hψ, hp⟩ := exists_seq_forall_of_frequently hf
  exact ⟨ψ, (ho.along (hφ.comp hψ)).separated (hs.along (hφ.comp hψ))
    (Eventually.of_forall hp)⟩

end Rati.SLT.DiscountProbe.FreshPanel
