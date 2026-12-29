/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationChoices
import RatiSLT.BatchPrepared
import RatiSLT.PooledSeparation

/-!
# Exact costs of answering a menu after collecting fresh data

Each menu has finitely many actions with continuous affine payoffs.
The same questions work for every menu. Pointwise vanishing regret even
with feedback requires the moment orders and the number of population
means needed by the essential payoff gaps. These suffice uniformly with
assignments fixed in advance.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y J : ℕ → Type*} [∀ i, Fintype (Y i)] {L : Links S Y}
    {I B D : Type*} [Fintype B] [Nonempty B] {u : I → Population → B → ℝ}
    [MetricSpace D] {F : Population → D} {k : ℕ} {μ ν : Population}

theorem affine_individual (S : Schedule) (i : ℕ) (a : Row (S.m i)) :
    (mixtures Signal).Affine (fun μ => S.individual i μ a) :=
  affine_population (fun i => records (S.m i) (S.d i)) i a

theorem available_of_actions (hs : Vanishing S) (h : AdaptiveActions L S.individual u)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures Signal).Affine (fun μ => u i μ a))
    (hf : Continuous F) (hg : FromGaps u F) (hk : 0 < k)
    (he : MatchBelow k μ ν) (hn : F μ ≠ F ν) : LinkAvailable S L k := by
  have : Nonempty Population := ⟨neutral⟩
  obtain ⟨T, hT⟩ := h.raw (affine_individual S) hu ha hf hg
  have hm := record_length (S := S) hs (R := T) hT hf he hn
  refine ⟨hm, linkEnough_iff.mpr ⟨h.grows (affine_individual S) hu ha hg hn, ?_⟩⟩
  obtain ⟨z, t, ht, hw⟩ := h.evidence (affine_individual S) hu ha hg hn
  let ξ := (mixtures Signal).mix z μ t
  let ζ := (mixtures Signal).mix z ν t
  have he' : MatchBelow k ξ ζ := by
    intro j hj
    unfold ξ ζ
    rw [affine_moment j _ _ _ ⟨ht.1, ht.2.le⟩, affine_moment j _ _ _ ⟨ht.1, ht.2.le⟩, he j hj]
  obtain ⟨C, hc, hb⟩ := he'.log_bound hk
  refine tendsto_atTop_mono' _ ?_ (hw.const_mul_atTop (inv_pos.mpr hc))
  filter_upwards [hs.right.eventually hb] with i hi
  change C⁻¹ * (BinaryLink.total (L i) * (1 - affinity (S.m i) (S.d i) ξ ζ)) ≤ _
  rw [inv_mul_le_iff₀ hc, mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (total_nonneg _)
  linarith only [hi (S.m i), Real.log_le_sub_one_of_pos
    (record_affinity_positive (S.m i) (S.d i) ξ ζ)]

/-- The task index is unrestricted. The guarantee is for each fixed
task, with a single observation scheme chosen before knowing it. -/
theorem adaptive_actions_iff (hs : Vanishing S)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures Signal).Affine (fun μ => u i μ a)) :
    AdaptiveActions L S.individual u ↔ FromMoments (LinkAvailable S L) (gapProfile u) := by
  have : Nonempty Population := ⟨neutral⟩
  let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  obtain ⟨g, hg, he⟩ := countable_coordinates (continuous_gapProfile hu)
  constructor
  · intro h μ ν hm
    apply (he μ ν).mp
    have ht : FromMoments (LinkAvailable S L) g := fromMoments_of_separation fun hk h' hn =>
      available_of_actions hs h hu ha hg (fromGaps_of_eq fun x y => (he x y).mpr) hk h' hn
    exact ht μ ν hm
  intro h
  have ht : FromMoments (LinkAvailable S L) g := fun μ ν hm => (he μ ν).mpr (h μ ν hm)
  have hp := ht.planned (I := fun i => Fin (i+1)) hs hg (by simpa using tendsto_add_atTop_nat 1)
  exact (hp.preassigned.actions_of hu ha hg (fun x y => (he x y).mp)).prepared.adaptive

variable [∀ i, Nonempty (J i)]

section
variable [∀ i, Finite (J i)]

/-- Pointwise success with feedback suffices to estimate every
continuous function of the essential gaps uniformly without feedback.
The new questions can differ from the original ones. -/
theorem estimate_of_actions (hs : Vanishing S)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures Signal).Affine (fun μ => u i μ a))
    (h : PreparedActions L S.individual J u) (hf : Continuous F) (hg : FromGaps u F) :
    Preassigned L S.individual J F := by
  have : Nonempty Population := ⟨neutral⟩
  let _ : ∀ i, Fintype (J i) := fun _ => Fintype.ofFinite _
  refine preassigned_of_fits hs hf (fromMoments_of_separation fun hk he hn =>
    available_of_actions hs h.adaptive hu ha hf hg hk he hn) ?_
  exact fits_actions (L := L) (fun i => records (S.m i) (S.d i))
    (fun _ => continuous_record _ _) hu ha h hf hg

theorem prepared_actions_target (hs : Vanishing S)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures Signal).Affine (fun μ => u i μ a))
    (hf : Continuous F) (he : ∀ x y, F x = F y ↔ gapProfile u x = gapProfile u y) :
    PreparedActions L S.individual J u ↔ Preassigned L S.individual J F := by
  have : Nonempty Population := ⟨neutral⟩
  exact ⟨fun h => estimate_of_actions hs hu ha h hf (fromGaps_of_eq fun x y => (he x y).mpr),
    fun h => (h.actions_of hu ha hf (fun x y => (he x y).mp)).prepared⟩

theorem prepared_actions_assigned (hs : Vanishing S)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures Signal).Affine (fun μ => u i μ a)) :
    PreparedActions L S.individual J u ↔ AssignedActions L S.individual J u := by
  have : Nonempty Population := ⟨neutral⟩
  let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  obtain ⟨g, hg, he⟩ := countable_coordinates (continuous_gapProfile hu)
  refine ⟨fun h => ?_, AssignedActions.prepared⟩
  exact ((prepared_actions_target hs hu ha hg he).mp h).actions_of hu ha hg
    (fun x y => (he x y).mp)

end

theorem prepared_actions_iff [∀ i, Fintype (J i)] (hs : Vanishing S)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures Signal).Affine (fun μ => u i μ a)) :
    PreparedActions L S.individual J u ↔
      FromMoments (LinkAvailable S L) (gapProfile u) ∧ FitsQuestions J (gapProfile u) := by
  let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  obtain ⟨g, hg, he⟩ := countable_coordinates (continuous_gapProfile hu)
  rw [prepared_actions_target hs hu ha hg he, ← prepared_iff_preassigned hs hg,
    prepared_iff hs hg, FitsQuestions.congr he]
  simp only [FromMoments, he]

theorem constant_actions_iff [NeZero k] (hs : Vanishing S)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures Signal).Affine (fun μ => u i μ a)) :
    PreparedActions L S.individual (fun _ => Fin k) u ↔
      FromMoments (LinkAvailable S L) (gapProfile u) ∧ FromMeans k (gapProfile u) := by
  let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  obtain ⟨g, hg, he⟩ := countable_coordinates (continuous_gapProfile hu)
  rw [prepared_actions_target hs hu ha hg he]
  change QuestionsUniform L S.individual (Fin k) g ↔ _
  rw [questions_uniform_iff hs hg, questions_iff hs hg, FromMeans.congr he]
  simp only [FromMoments, he]

end Rati.SLT.DiscountProbe.FreshPanel
