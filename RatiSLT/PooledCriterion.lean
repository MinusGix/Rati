/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledEstimation
import RatiSLT.PooledSeparation
import RatiSLT.PopulationLists

/-! # Exactly what can be learned from retained panels

A pair can be separated if and only if it differs on a pooled
moment. For a continuous decision, pairwise separation already
suffices for one uniformly consistent estimator. This contrasts
with discarding past panels, where the number of actions per
person imposes a further restriction.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}
open MeasureTheory.LevyProkhorov
variable {D : Type*} [MetricSpace D] {F : Population → D}

theorem pooled_pair_iff (hs : Vanishing S) :
    Tendsto (fun n => 1 - tvDist (S.pooled n μ) (S.pooled n ν)) atTop (𝓝 0) ↔
      ∃ j, 0 < j ∧ Pooled S j ∧ moment j μ ≠ moment j ν := by
  constructor
  · intro ht
    by_contra! he
    exact (pooled_overlap_iff S μ ν).mp ht (summable_cost hs he)
  rintro ⟨j, hj, hp, hn⟩
  obtain ⟨_, hu⟩ := hp.estimable hs hj
  exact hu.consistent.separates (dist_pos.mpr hn)

omit [MetricSpace D] in
theorem pooled_separates_iff (hs : Vanishing S) :
    Separates S.pooled F ↔ FromMoments (Pooled S) F := by
  constructor
  · intro h μ ν he
    by_contra hn
    obtain ⟨j, hj, hp, hd⟩ := (pooled_pair_iff hs).mp (h μ ν hn)
    exact hd (he j hj hp)
  intro h μ ν hn
  apply (pooled_pair_iff hs).mpr
  by_contra! he
  exact hn (h μ ν he)

theorem FromMoments.pooled (h : FromMoments (Pooled S) F)
    (hs : Vanishing S) (hf : Continuous F) : Estimable S.pooled F := by
  let I := {j : ℕ // 0 < j ∧ Pooled S j}
  have : Nonempty Population := ⟨neutral⟩
  refine Estimable.of_tests (g := fun j : I => moment j.val)
    (fun j => continuous_moment _) (fun j => j.property.2.estimable hs j.property.1) hf ?_
  exact fun μ ν he => h μ ν fun j hj h' => he ⟨j, hj, h'⟩

theorem pooled_consistent_iff (hs : Vanishing S) (hf : Continuous F) :
    (∃ R, Consistent S.pooled F R) ↔ FromMoments (Pooled S) F := by
  refine ⟨fun ⟨_, hc⟩ => (pooled_separates_iff hs).mp
    fun _ _ hn => hc.separates (dist_pos.mpr hn), fun h => ?_⟩
  obtain ⟨_, hu⟩ := h.pooled hs hf
  exact ⟨_, hu.consistent⟩

theorem pooled_estimable_iff (hs : Vanishing S) (hf : Continuous F) :
    Estimable S.pooled F ↔ FromMoments (Pooled S) F :=
  ⟨fun ⟨_, hu⟩ => (pooled_consistent_iff hs hf).mp ⟨_, hu.consistent⟩,
    fun h => h.pooled hs hf⟩

theorem pooled_lists_iff (hs : Vanishing S) :
    (∀ e : ℕ → Population, ∃ R,
      Consistent (fun i n => S.pooled i (e n)) (F ∘ e) R) ↔ FromMoments (Pooled S) F :=
  separates_iff_lists.symm.trans (pooled_separates_iff hs)

/-- An unobserved moment can vary while fixing all lower moments
and every observed moment, including higher ones of the other parity. -/
theorem parity_moment_witness {P : ℕ → Prop}
    (lower : ∀ {i j}, P i → j ≤ i → width j = width i → P j)
    (hk : 0 < k) (hp : ¬ P k) :
    ∃ μ ν : Population, MatchBelow k μ ν ∧ moment k μ ≠ moment k ν ∧
      ∀ j, 0 < j → P j → moment j μ = moment j ν := by
  obtain ⟨μ, ν, ha, hn⟩ := moment_pair hk
  rcases Nat.even_or_odd k with he | ho
  · refine ⟨oddMix μ μ, oddMix ν ν, ?_, by
      rwa [symmetric_even_moment he, symmetric_even_moment he], ?_⟩
    · intro j hj
      rcases Nat.even_or_odd j with he' | ho'
      · rw [symmetric_even_moment he', symmetric_even_moment he', ha j hj]
      rw [symmetric_odd_moment ho', symmetric_odd_moment ho']
    intro j _ hj
    rcases Nat.even_or_odd j with he' | ho'
    · have hlt : j < k :=
        lt_of_not_ge fun hl => hp (lower hj hl (by rw [width_even he, width_even he']))
      rw [symmetric_even_moment he', symmetric_even_moment he', ha j hlt]
    rw [symmetric_odd_moment ho', symmetric_odd_moment ho']
  refine ⟨oddMix μ ν, oddMix ν μ, ?_, ?_, ?_⟩
  · intro j hj
    rcases Nat.even_or_odd j with he' | ho'
    · exact oddMix_even he' _ _
    exact sub_eq_zero.mp ((oddMix_odd ho' μ ν).trans (sub_eq_zero.mpr (ha j hj)))
  · exact fun h => hn (sub_eq_zero.mp ((oddMix_odd ho μ ν).symm.trans (sub_eq_zero.mpr h)))
  intro j _ hj
  rcases Nat.even_or_odd j with he' | ho'
  · exact oddMix_even he' _ _
  have hlt : j < k :=
    lt_of_not_ge fun hl => hp (lower hj hl (by rw [width_odd ho, width_odd ho']))
  exact sub_eq_zero.mp ((oddMix_odd ho' μ ν).trans (sub_eq_zero.mpr (ha j hlt)))

theorem pooled_moment_witness (hk : 0 < k) (hp : ¬ Pooled S k) :
    ∃ μ ν : Population, MatchBelow k μ ν ∧ moment k μ ≠ moment k ν ∧
      ∀ j, 0 < j → Pooled S j → moment j μ = moment j ν :=
  parity_moment_witness (fun h hj he => h.lower hj he.le) hk hp

/-- Also applies when link strength replaces the number of people. -/
theorem from_parity_moment_iff {P : ℕ → Prop}
    (lower : ∀ {i j}, P i → j ≤ i → width j = width i → P j) (hk : 0 < k) :
    FromMoments P (moment k) ↔ P k := by
  refine ⟨fun h => ?_, fun h μ ν he => he k hk h⟩
  by_contra hp
  obtain ⟨μ, ν, _, hn, he⟩ := parity_moment_witness lower hk hp
  exact hn (h μ ν he)

theorem from_pooled_moment_iff (S : Schedule) (hk : 0 < k) :
    FromMoments (Pooled S) (moment k) ↔ Pooled S k :=
  from_parity_moment_iff (fun h hj he => h.lower hj he.le) hk

theorem pooled_moment_iff (hs : Vanishing S) (hk : 0 < k) :
    Estimable S.pooled (moment k) ↔ Pooled S k :=
  (pooled_estimable_iff hs (continuous_moment k)).trans (from_pooled_moment_iff S hk)

theorem from_parity_law_iff {P : ℕ → Prop}
    (lower : ∀ {i j}, P i → j ≤ i → width j = width i → P j) :
    FromMoments P (probabilityMeasureHomeomorph (Ω := Signal)) ↔ ∀ j, 0 < j → P j := by
  constructor
  · intro h j hj
    apply (from_parity_moment_iff lower hj).mp
    exact fun μ ν he => congrArg (moment j) (probabilityMeasureHomeomorph.injective (h μ ν he))
  intro h μ ν he
  apply congrArg
  apply population_ext
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [moment_zero, moment_zero]
  exact he j hj (h j hj)

theorem pooled_full_law_iff (hs : Vanishing S) :
    Estimable S.pooled (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      ∀ j, 0 < j → Pooled S j := by
  rw [pooled_estimable_iff hs probabilityMeasureHomeomorph.continuous]
  exact from_parity_law_iff (fun h hj he => h.lower hj he.le)

theorem pooled_of_fresh (hs : Vanishing S) (hf : Continuous F)
    (h : Estimable S.experiments F) : Estimable S.pooled F := by
  apply (pooled_estimable_iff hs hf).mpr
  exact fun μ ν he => (estimable_iff_available hs hf).mp h μ ν fun j hj ha =>
    he j hj (ha.pooled hj)

end Rati.SLT.DiscountProbe.FreshPanel
