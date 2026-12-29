/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.HistoryQuestions
import RatiSLT.PopulationPrepared
import Rati.Learning.BinaryVariable

/-!
# Adaptively choosing questions about nested histories

With a budget counting every question that might be selected,
one can make all assignments in advance and attain the same
criterion uniformly over all populations.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Panel BinaryLink LawFamily

variable {W D : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace D] {F : ProbabilityMeasure W → D} {p q : ProbabilityMeasure W}
    {M : HistoryModel W} {n N : ℕ → ℕ}
    {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {I : ℕ → Type*} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

theorem preassigned_of_fits [Nonempty (ProbabilityMeasure W)]
    (hc : M.ContinuousRows) (hf : Continuous F) (h : IdentifiedAlong M.panel F n)
    (hs : Tendsto (fun i => total (K i)) atTop atTop) (hm : FitsQuestions I F) :
    Preassigned K (fun i => M.panel.law (n i)) I F := by
  refine preassigned_of_sizes (fun k hk hb => ?_) fun hi => ?_
  · have : NeZero k := ⟨hk.ne'⟩
    exact uniform_of_means hc hf h hs (hm k hb)
  have hu : Planned K (fun i => M.panel.law (n i)) I F :=
    Survey.link_uniform h hc.regular hf hi hs
  exact hu.preassigned

theorem prepared_iff (hc : M.ContinuousRows) (hf : Continuous F) (hne : F p ≠ F q) :
    Prepared K (fun i => M.panel.law (n i)) I F ↔
      IdentifiedAlong M.panel F n ∧ Tendsto (fun i => total (K i)) atTop atTop ∧
      FitsQuestions I F := by
  have : Nonempty (ProbabilityMeasure W) := ⟨p⟩
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := (Survey.central_iff hc.regular hf
      (infinite_population_target hf hne) (K := K) (n := n)).mp h.adaptive.central
    exact ⟨ha, hb, fits_prepared (L := K) (fun i => M.rows (n i))
      (fun i a => (continuous_apply a).comp (hc.regular (n i))) hf h⟩
  rintro ⟨h, hs, hm⟩
  exact (preassigned_of_fits hc hf h hs hm).prepared

omit [∀ i, Fintype (I i)] in
theorem prepared_iff_preassigned [∀ i, Finite (I i)] (hc : M.ContinuousRows)
    (hf : Continuous F) (hne : F p ≠ F q) :
    Prepared K (fun i => M.panel.law (n i)) I F ↔
      Preassigned K (fun i => M.panel.law (n i)) I F := by
  let _ : ∀ i, Fintype (I i) := fun _ => Fintype.ofFinite _
  have : Nonempty (ProbabilityMeasure W) := ⟨p⟩
  refine ⟨fun h => ?_, Preassigned.prepared⟩
  obtain ⟨ha, hb, hm⟩ := (prepared_iff hc hf hne).mp h
  exact preassigned_of_fits hc hf ha hb hm

end Rati.SLT.BinaryEvidence.HistoryModel
