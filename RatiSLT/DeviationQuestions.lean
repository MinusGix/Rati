/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DeviationLaw
import RatiSLT.MomentQuestions
import RatiSLT.PooledCriterion
import RatiSLT.BatchFollowup
import RatiSLT.BatchPrepared

/-!
# Two successive questions or an unbounded list fixed in advance

Mean absolute deviation costs as much evidence as a full population
law. On fresh panels any preassigned survey must have a diverging
number of questions. Two groups suffice when the second question
can depend on the first replies.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink MeasureTheory.LevyProkhorov

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {L : Links S Y}

/-- No finite list of averages determines the decision, even with
exact noiseless access to those averages. -/
theorem deviation_infinite (m : ℕ) : ¬ FromMeans m meanDeviation := by
  intro h
  have : Nonempty Population := ⟨neutral⟩
  obtain ⟨g, hg, he⟩ := h.exact continuous_meanDeviation
  have hs : FromMeans m (momentSquares (m+1)) :=
    ⟨g, hg, fun μ ν e => congrArg _ (deviation_law ((he μ ν).mp e))⟩
  exact (Nat.lt_succ_self m).not_ge (momentSquares_dimension hs)

theorem deviation_menu_grows {I : ℕ → Type*} [∀ i, Fintype (I i)]
    (b : ∀ i, I i → Channel (Row (S.m i)) Bool ℝ) (q : ∀ i, Fin (S.N i) → I i)
    {R : Rule (fun i => Fin (S.N i) → Y i) ℝ}
    (h : Consistent (fun i μ =>
      receive (L i) (q i) (fun j => (S.individual i μ).bind (b i j).kernel)) meanDeviation R) :
    Tendsto (fun i => Fintype.card (I i)) atTop atTop := by
  have : Nonempty Population := ⟨neutral⟩
  refine tendsto_atTop.mpr fun m => ?_
  by_contra! hn
  exact deviation_infinite m (fromMeans_subsequence (L := L)
    (fun i => records (S.m i) (S.d i)) (fun _ => continuous_record _ _)
    continuous_meanDeviation b q h (hn.mono fun _ hi => hi.le))

theorem deviation_no_questions (k : ℕ) : ¬ Questions L S.individual (Fin k) meanDeviation :=
  fun h => deviation_infinite _ (means_of_questions continuous_meanDeviation h)

/-- For any selection of accessible moments the deviation and
the entire population impose the same identification condition. -/
theorem deviation_moments {P : ℕ → Prop} : FromMoments P meanDeviation ↔
    FromMoments P (probabilityMeasureHomeomorph (Ω := Signal)) := by
  constructor
  · intro h μ ν he
    apply congrArg
    apply deviation_law
    intro ρ t ht
    apply h
    intro j hj hp
    rw [affine_moment j _ _ _ ht, affine_moment j _ _ _ ht, he j hj hp]
  exact fun h μ ν e => congrArg _ (probabilityMeasureHomeomorph.injective (h μ ν e))

theorem deviation_pooled (hs : Vanishing S) :
    Estimable S.pooled meanDeviation ↔ ∀ j, 0 < j → Pooled S j := by
  rw [pooled_estimable_iff hs continuous_meanDeviation, deviation_moments,
    ← pooled_estimable_iff hs probabilityMeasureHomeomorph.continuous, pooled_full_law_iff hs]

theorem deviation_fresh (hs : Vanishing S) :
    Estimable S.experiments meanDeviation ↔ Tendsto S.m atTop atTop ∧ ∀ j, 0 < j → Enough S j := by
  rw [estimable_iff_available hs continuous_meanDeviation, deviation_moments,
    ← estimable_iff_available hs probabilityMeasureHomeomorph.continuous, full_law_iff_available hs]

theorem deviation_adaptive (hs : Vanishing S) :
    Adaptive L S.individual meanDeviation ↔ ∀ j, 0 < j → LinkAvailable S L j := by
  rw [adaptive_iff hs continuous_meanDeviation, deviation_moments,
    fromMoments_law_iff (fun hi hj => hi.lower hj)]

variable {I : ℕ → Type*} [∀ i, Fintype (I i)]

/-- Even a survey adapting after every reply must have a diverging
list of questions when all branches are counted. -/
theorem deviation_prepared_grows (h : Prepared L S.individual I meanDeviation) :
    Tendsto (fun i => Fintype.card (I i)) atTop atTop := by
  have : Nonempty Population := ⟨neutral⟩
  refine tendsto_atTop.mpr fun m => ?_
  by_contra! hn
  exact deviation_infinite m (fromMeans_prepared (L := L)
    (fun i => records (S.m i) (S.d i)) (fun _ => continuous_record _ _)
    continuous_meanDeviation h (hn.mono fun _ hi => hi.le))

theorem deviation_feedback_grows (h : WithFollowup L S.individual I meanDeviation) :
    Tendsto (fun i => Fintype.card (I i)) atTop atTop := by
  have he := deviation_prepared_grows (S := S) h.prepared
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [he.eventually (eventually_ge_atTop (m+1))] with i hi
  simpa using hi

variable [∀ i, Nonempty (I i)]

/-- The first group estimates the mean. The second estimates the
average absolute distance from a value selected using that estimate. -/
theorem deviation_two (hs : Vanishing S) (h : ∀ j, 0 < j → LinkAvailable S L j)
    (hi : Tendsto (fun i => Fintype.card (I i)) atTop atTop) :
    WithFollowup L S.individual I meanDeviation := by
  have hu (g : Signal → ℝ) (hg : Continuous g) :
      Adaptive L S.individual (populationMean g) := by
    apply (adaptive_iff hs (continuous_populationMean hg)).mpr
    intro μ ν he
    exact congrArg _ (probabilityMeasureHomeomorph.injective
      ((fromMoments_law_iff (fun hi hj => hi.lower hj)).mpr h μ ν he))
  exact followup_means hs (continuous_power 1) continuous_distanceScore
    (hu _ (continuous_power _)) (fun z => hu _ (continuous_distanceScore z))
    (fun z μ => deviationAt_lipschitz μ z (moment 1 μ)) hi

theorem deviation_followup_iff (hs : Vanishing S) :
    WithFollowup L S.individual I meanDeviation ↔
      (∀ j, 0 < j → LinkAvailable S L j) ∧
      Tendsto (fun i => Fintype.card (I i)) atTop atTop := by
  exact ⟨fun h => ⟨(deviation_adaptive hs).mp h.adaptive, deviation_feedback_grows h⟩,
    fun h => deviation_two hs h.1 h.2⟩

omit [∀ i, Fintype (I i)] in
/-- Counting all possible questions, including unchosen ones,
eliminates the separation for this decision. -/
theorem deviation_planned_iff [∀ i, Finite (I i)] (hs : Vanishing S) :
    Planned L S.individual I meanDeviation ↔ WithFollowup L S.individual I meanDeviation := by
  let _ : ∀ i, Fintype (I i) := fun _ => Fintype.ofFinite _
  rw [deviation_followup_iff hs]
  refine ⟨fun h => ⟨(deviation_adaptive hs).mp h.preassigned.prepared.adaptive,
    deviation_prepared_grows h.preassigned.prepared⟩, fun h => ?_⟩
  exact (planned_iff hs continuous_meanDeviation h.2).mpr ((deviation_adaptive hs).mpr h.1)

omit [∀ i, Fintype (I i)] in
theorem deviation_prepared_iff [∀ i, Finite (I i)] (hs : Vanishing S) :
    Prepared L S.individual I meanDeviation ↔ WithFollowup L S.individual I meanDeviation := by
  let _ : ∀ i, Fintype (I i) := fun _ => Fintype.ofFinite _
  refine ⟨fun h => deviation_two hs ((deviation_adaptive hs).mp h.adaptive)
    (deviation_prepared_grows h), fun h => ?_⟩
  exact ((deviation_planned_iff hs).mpr h).preassigned.prepared

end Rati.SLT.DiscountProbe.FreshPanel
