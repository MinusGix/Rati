/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AllLengths
import RatiSLT.MomentTransfer
import RatiSLT.PopulationLists

/-! # Which decisions can be made on every countable list?

When one action per person recurs, only the odd orders with
divergent effective panel size can be used. The target can be
any continuous function of the corresponding moments.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {D : Type*} [MetricSpace D] {F : Population → D} {P Q : ℕ → Prop}
open Experiments
variable {S : Schedule}

def Testable (S : Schedule) (j : ℕ) : Prop :=
  Enough S j ∧ (Odd j ∨ ∀ᶠ i in atTop, 2 ≤ S.m i)

theorem Available.testable (h : Available S k) (hk : 0 < k) : Testable S k := by
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with he | hl
  · exact ⟨h.2, Or.inl (he ▸ (by decide : Odd 1))⟩
  exact ⟨h.2, Or.inr (h.1.mono fun _ hi => le_trans hl hi)⟩

omit [MetricSpace D] in
theorem FromMoments.separates (h : FromMoments (Testable S) F) (hs : Vanishing S) :
    Separates S.experiments F := by
  intro μ ν hn
  have hx : ∃ j, 0 < j ∧ Testable S j ∧ moment j μ ≠ moment j ν := by
    by_contra! he
    exact hn (h μ ν he)
  obtain ⟨j, hj, ⟨hN, ht⟩, hd⟩ := hx
  obtain ⟨k, hk, ha, he⟩ := first_difference (fun h => hn (congrArg F h))
  have hkj : k ≤ j := le_of_not_gt fun hlt => hd (ha _ hlt)
  have hb := (enough_iff_budget _ _).mp (hN.lower hkj)
  refine (all_lengths_iff hs hk ha he).mpr ⟨hb.2, .inl hb.1, ?_⟩
  exact ht.symm.imp_right fun ho => ⟨j, ho, hd, ((enough_iff_budget _ _).mp hN).2.single⟩

theorem from_testable (hs : Vanishing S) (hf : Continuous F)
    (h : Separates S.experiments F) : FromMoments (Testable S) F := by
  by_cases hm : ∀ᶠ i in atTop, 0 < S.m i
  · have hp : FromMoments (Enough S) F := determined_of_separation hs hm hf h
    by_cases hl : ∀ᶠ i in atTop, 2 ≤ S.m i
    · exact fun μ ν he => hp μ ν fun j hj hj' => he j hj ⟨hj', .inr hl⟩
    have ho : FromMoments Odd F := by
      intro μ ν he
      by_contra hn
      have ht : Separated S μ ν := h μ ν hn
      have hr : ∃ᶠ i in atTop, S.m i = 1 :=
        ((not_eventually.mp hl).and_eventually hm).mono fun _ hi => by omega
      obtain ⟨j, hj, hd⟩ := ht.odd_difference hs hr
      exact hd (he j hj.pos hj)
    exact fun μ ν he => hp.odd_intersection ho hf μ ν fun j hj ht =>
      he j hj ⟨ht.1, .inl ht.2⟩
  intro μ ν _
  by_contra hn
  have ht : Separated S μ ν := h μ ν hn
  obtain ⟨k, hk, ha, _⟩ := first_difference (fun h => hn (congrArg F h))
  exact hm ((ht.budget hs hk ha).positive_length hk)

theorem separates_iff_testable (hs : Vanishing S) (hf : Continuous F) :
    Separates S.experiments F ↔ FromMoments (Testable S) F :=
  ⟨from_testable hs hf, fun h => h.separates hs⟩

theorem lists_iff_testable (hs : Vanishing S) (hf : Continuous F) :
    (∀ e : ℕ → Population, ∃ R,
      Consistent (fun i n => S.experiments i (e n)) (F ∘ e) R) ↔
        FromMoments (Testable S) F :=
  separates_iff_lists.symm.trans (separates_iff_testable hs hf)

theorem exact_iff_testable (hs : Vanishing S) (hf : Continuous F) :
    (∀ e : ℕ → Population, ∃ R,
      Exact (fun i n => S.experiments i (e n)) (F ∘ e) R) ↔
        FromMoments (Testable S) F := by
  refine ⟨fun h => (lists_iff_testable hs hf).mp fun e => ?_, fun h e => ?_⟩
  · obtain ⟨R, he⟩ := h e
    exact ⟨R, he.consistent⟩
  exact Separates.exact fun i j => h.separates hs (e i) (e j)

theorem even_not_from_odd (hk : 0 < k) (he : Even k) :
    ¬ FromMoments Odd (moment k) := by
  let x : Signal := ⟨1, by constructor <;> norm_num⟩
  let δ : Population := ⟨Measure.dirac x, inferInstance⟩
  have hz (j : ℕ) (hj : 0 < j) : moment j neutral = 0 := by
    simp [moment, populationMean, neutral, zeroSignal, power, zero_pow hj.ne']
  have hd : moment k δ = 1 := by simp [moment, populationMean, δ, power, x]
  intro h
  have hh := h (oddMix δ δ) neutral (fun j hj ho => by
    rw [oddMix_moment, ho.neg_one_pow, hz j hj]
    ring)
  rw [oddMix_moment, he.neg_one_pow, hd, hz k hk] at hh
  norm_num at hh

/-- A single action suffices for each odd order when there are
enough people. An even order needs two actions eventually.
A learner for all populations still needs k actions eventually. -/
theorem moment_testable_iff (hs : Vanishing S) (hk : 0 < k) :
    (∀ e : ℕ → Population, ∃ R, Exact (fun i n => S.experiments i (e n)) (moment k ∘ e) R) ↔
      Testable S k := by
  rw [exact_iff_testable hs (continuous_moment k)]
  refine ⟨fun h => ?_, fun ht μ ν he => he k hk ht⟩
  constructor
  · obtain ⟨μ, ν, ha, he⟩ := moment_pair hk
    by_contra hn
    exact he (h μ ν fun j _ hj => ha _ (lt_of_not_ge fun hle => hn (hj.1.lower hle)))
  rcases Nat.even_or_odd k with he | ho
  · refine .inr (by_contra fun hn => even_not_from_odd hk he ?_)
    exact fun μ ν h' => h μ ν fun j hj ht => h' j hj (ht.2.resolve_right hn)
  exact .inl ho

end Rati.SLT.DiscountProbe.FreshPanel
