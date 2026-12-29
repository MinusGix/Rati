/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchIdentification
import RatiSLT.PairSeparation

/-! # Learning with a known countable list of populations

With at least two actions per person, the effective panel sizes
alone decide which continuous targets can be learned on every list.
The estimator can depend on the list. One estimator for all
populations also needs enough actions on the same person.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {D : Type*} [MetricSpace D]
    {F : Population → D} {R : Rule S.Data D}

omit [MetricSpace D] in
theorem Determined.separates (h : Determined S F) (hs : Vanishing S)
    (hm : ∀ᶠ i in atTop, 2 ≤ S.m i) : Separates S.experiments F := by
  intro μ ν hn
  obtain ⟨k, hk, ha, he⟩ := first_difference (fun h => hn (congrArg F h))
  refine ha.separated hk he hs hm ?_
  by_contra hN
  exact hn (h μ ν fun j _ hj => ha _ (lt_of_not_ge fun hle => hN (hj.lower hle)))

theorem separation_iff (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i)
    (hf : Continuous F) : Separates S.experiments F ↔ Determined S F :=
  ⟨determined_of_separation hs (hm.mono fun _ h => lt_of_lt_of_le (by decide) h) hf,
    fun h => h.separates hs hm⟩

/-- The same condition is necessary and sufficient for pointwise
consistency on every countable list, even for exact recovery. -/
theorem every_list_iff (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i)
    (hf : Continuous F) :
    (∀ e : ℕ → Population, ∃ R,
      Consistent (fun i n => S.experiments i (e n)) (F ∘ e) R) ↔ Determined S F :=
  separates_iff_lists.symm.trans (separation_iff hs hm hf)

theorem exact_lists_iff (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i)
    (hf : Continuous F) :
    (∀ e : ℕ → Population, ∃ R,
      Exact (fun i n => S.experiments i (e n)) (F ∘ e) R) ↔ Determined S F := by
  refine ⟨fun h => (every_list_iff hs hm hf).mp fun e => ?_, fun h e => ?_⟩
  · obtain ⟨R, he⟩ := h e
    exact ⟨R, he.consistent⟩
  exact Separates.exact fun i j => h.separates hs hm (e i) (e j)

theorem moment_lists_iff (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i) (hk : 0 < k) :
    (∀ e : ℕ → Population, ∃ R,
      Exact (fun i n => S.experiments i (e n)) (moment k ∘ e) R) ↔ Enough S k := by
  rw [exact_lists_iff hs hm (continuous_moment k)]
  refine ⟨fun h => ?_, fun h μ ν he => he k hk h⟩
  obtain ⟨μ, ν, ha, he⟩ := moment_pair hk
  by_contra hn
  exact he (h μ ν fun j _ hj => ha j (lt_of_not_ge fun hle => hn (hj.lower hle)))

/-- When all positive orders have divergent effective sizes, any known countable
list admits exact pointwise recovery of the population itself. -/
theorem exact_population_list {I : Type*} [Countable I] [Nonempty I] (e : I → Population)
    (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i)
    (hN : ∀ j, 0 < j → Enough S j) :
    ∃ R, Exact (fun i n => S.experiments i (e n)) e R := by
  apply Separates.exact
  intro x y hn
  obtain ⟨k, hk, ha, he⟩ := first_difference hn
  exact ha.separated hk he hs hm (hN k hk)

/-- A dense list enjoys no advantage for uniform consistency. -/
theorem dense_list_iff {I : Type*} {e : I → Population} (he : DenseRange e)
    (hf : Continuous F) :
    Estimable (fun i n => S.experiments i (e n)) (F ∘ e) ↔ Estimable S.experiments F := by
  constructor
  · rintro ⟨R, h⟩
    exact ⟨R, h.of_dense he S.continuous_experiment hf⟩
  rintro ⟨R, h⟩
  exact ⟨R, fun ε hε δ hδ => (h ε hε δ hδ).mono fun _ hi n => hi (e n)⟩

end Rati.SLT.DiscountProbe.FreshPanel
