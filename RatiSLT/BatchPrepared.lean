/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchQuestions
import RatiSLT.PopulationPrepared
import Rati.Learning.BinaryVariable

/-!
# When the cost counts every question prepared

Even changing the next question after every reply cannot improve
on a preassigned survey with the same list size. Only the available
moments and the dimension of the decision matter.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {D : Type*} [MetricSpace D]
    {F : Population → D} {I : ℕ → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

/-- No lower bound on the rate of growth of the list is needed. -/
theorem FromMoments.planned (h : FromMoments (LinkAvailable S L) F)
    (hs : Vanishing S) (hf : Continuous F)
    (hi : Tendsto (fun i => Fintype.card (I i)) atTop atTop) : Planned L S.individual I F := by
  let J := {j : ℕ // 0 < j ∧ LinkAvailable S L j}
  have : Nonempty Population := ⟨neutral⟩
  exact Planned.of_tests (g := fun j : J => moment j.val) (fun _ => continuous_moment _)
    (fun j => j.property.2.readable hs j.property.1) hf
    (fun μ ν he => h μ ν fun j hj h' => he ⟨j, hj, h'⟩) hi

theorem preassigned_of_fits (hs : Vanishing S) (hf : Continuous F)
    (hm : FromMoments (LinkAvailable S L) F) (h : FitsQuestions I F) :
    Preassigned L S.individual I F := by
  apply preassigned_of_sizes _ fun hi => (hm.planned hs hf hi).preassigned
  intro k hk hb
  have : NeZero k := ⟨hk.ne'⟩
  exact questions_of_means hs hf hm (h k hb)

theorem prepared_iff (hs : Vanishing S) (hf : Continuous F) :
    Prepared L S.individual I F ↔ FromMoments (LinkAvailable S L) F ∧ FitsQuestions I F := by
  have : Nonempty Population := ⟨neutral⟩
  exact ⟨fun h => ⟨(adaptive_iff hs hf).mp h.adaptive,
    fits_prepared (L := L) (fun i => records (S.m i) (S.d i))
      (fun _ => continuous_record _ _) hf h⟩, fun h => (preassigned_of_fits hs hf h.1 h.2).prepared⟩

omit [∀ i, Fintype (I i)] in
/-- A pointwise adaptive protocol can be replaced by a uniformly
successful assignment made in advance, at the very same list sizes. -/
theorem prepared_iff_preassigned [∀ i, Finite (I i)] (hs : Vanishing S) (hf : Continuous F) :
    Prepared L S.individual I F ↔ Preassigned L S.individual I F := by
  let _ : ∀ i, Fintype (I i) := fun _ => Fintype.ofFinite _
  refine ⟨fun h => ?_, Preassigned.prepared⟩
  obtain ⟨hm, he⟩ := (prepared_iff hs hf).mp h
  exact preassigned_of_fits hs hf hm he

theorem planned_iff (hs : Vanishing S) (hf : Continuous F)
    (hi : Tendsto (fun i => Fintype.card (I i)) atTop atTop) :
    Planned L S.individual I F ↔ Adaptive L S.individual F :=
  ⟨fun h => h.preassigned.prepared.adaptive,
    fun h => ((adaptive_iff hs hf).mp h).planned hs hf hi⟩

end Rati.SLT.DiscountProbe.FreshPanel
