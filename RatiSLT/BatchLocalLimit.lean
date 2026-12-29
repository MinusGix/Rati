/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchLinkBudget
import RatiSLT.PopulationRange

/-!
# Local questions with noisy answers, including feedback

The optimal moment orders are unchanged by allowing the next question
to depend on the previous received answers. Impossibility only assumes
pointwise consistency. The matching fixed tests are uniformly consistent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k : ℕ} {D : Type*} [MetricSpace D]
    {F : Population → D} {μ ν : Population}

theorem link_available_of_adaptive (hs : Vanishing S) (hc : Adaptive L S.individual F)
    (hf : Continuous F) (hk : 0 < k) (ha : MatchBelow k μ ν) (h : F μ ≠ F ν) :
    LinkAvailable S L k := by
  have hC : Central L S.experiments F := hc.central
  obtain ⟨_, hu⟩ := hC.raw
  have hm := record_length hs hu hf ha h
  have hg := hC.grows (infinite_population_target hf h)
  obtain ⟨n, hn⟩ := separating_dilution hf h
  have ht := hc.necessary (r := fun i => fair (S.m i)) hn (share_pos n)
    (fun _ => fair_pos _) (fun _ => dilute_record _ _ _ _) (fun _ => dilute_record _ _ _ _)
  exact ⟨hm, (ha.dilute_both n).effective_grows hs
    (hm.mono fun _ hi => hk.trans_le hi) (fun _ => total_nonneg _) hg ht⟩

theorem adaptive_moment_iff (hs : Vanishing S) (hk : 0 < k) :
    Adaptive L S.individual (moment k) ↔ LinkAvailable S L k := by
  obtain ⟨_, _, ha, h⟩ := moment_pair hk
  exact ⟨fun hc => link_available_of_adaptive hs hc (continuous_moment _) hk ha h,
    fun he => (he.readable hs hk).common.fixed.adaptive⟩

theorem common_moment_iff (hs : Vanishing S) (hk : 0 < k) :
    CommonTest L S.individual (moment k) ↔ LinkAvailable S L k :=
  ⟨fun h => (adaptive_moment_iff hs hk).mp h.fixed.adaptive, fun h => (h.readable hs hk).common⟩

theorem FromMoments.fixed (h : FromMoments (LinkAvailable S L) F)
    (hs : Vanishing S) (hf : Continuous F) : Fixed L S.individual F := by
  let I := {j : ℕ // 0 < j ∧ LinkAvailable S L j}
  have : Nonempty Population := ⟨neutral⟩
  refine Fixed.of_tests (g := fun j : I => moment j.val) (fun _ => continuous_moment _)
    (fun j => j.property.2.readable hs j.property.1) hf ?_
  exact fun μ ν he => h μ ν fun j hj h' => he ⟨j, hj, h'⟩

theorem adaptive_iff (hs : Vanishing S) (hf : Continuous F) :
    Adaptive L S.individual F ↔ FromMoments (LinkAvailable S L) F :=
  ⟨fun hc => fromMoments_of_separation fun hk ha hn =>
    link_available_of_adaptive hs hc hf hk ha hn, fun h => (h.fixed hs hf).adaptive⟩

theorem fixed_iff (hs : Vanishing S) (hf : Continuous F) :
    Fixed L S.individual F ↔ FromMoments (LinkAvailable S L) F :=
  ⟨fun h => (adaptive_iff hs hf).mp h.adaptive, fun h => h.fixed hs hf⟩

theorem adaptive_iff_fixed (hs : Vanishing S) (hf : Continuous F) :
    Adaptive L S.individual F ↔ Fixed L S.individual F :=
  (adaptive_iff hs hf).trans (fixed_iff hs hf).symm

theorem adaptive_mean_iff (hs : Vanishing S)
    (hlo : ∀ j, 0 < j → j < k → LinkAvailable S L j) (hhi : ¬ LinkAvailable S L k)
    {g : Signal → ℝ} (hg : Continuous g) :
    Adaptive L S.individual (populationMean g) ↔ Below k g := by
  rw [adaptive_iff hs (continuous_populationMean hg),
    fromMoments_iff (fun hi hj => hi.lower hj) hlo hhi, below_iff k hg]

open MeasureTheory.LevyProkhorov in
theorem fixed_law_iff (hs : Vanishing S) :
    Fixed L S.individual (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      Tendsto S.m atTop atTop ∧ ∀ j, 0 < j → LinkEnough S L j := by
  rw [fixed_iff hs probabilityMeasureHomeomorph.continuous,
    fromMoments_law_iff (fun hi hj => hi.lower hj)]
  exact all_orders_iff (P := LinkEnough S L)

end Rati.SLT.DiscountProbe.FreshPanel
