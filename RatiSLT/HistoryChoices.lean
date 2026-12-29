/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.HistoryPrepared
import RatiSLT.PopulationChoices

/-!
# Preparing a survey of nested histories for future choices

No restriction on the number of possible tasks is needed. A single
preassigned design achieves uniform guarantees over populations for
each fixed task whenever pointwise learning with feedback is possible.
The growth condition disappears if every task admits a constant rule.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Panel BinaryLink LawFamily Experiments

variable {W D I B : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [Nonempty (ProbabilityMeasure W)] [Fintype B] [Nonempty B]
    {u : I → ProbabilityMeasure W → B → ℝ}
    [MetricSpace D] {F : ProbabilityMeasure W → D} {M : HistoryModel W} {n N : ℕ → ℕ}
    {Y J : ℕ → Type*} [∀ i, Fintype (Y i)] {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    [∀ i, Nonempty (J i)]

/-- For a constant target even a silent link suffices. -/
theorem preassigned_criterion [∀ i, Fintype (J i)] (hc : M.ContinuousRows) (hf : Continuous F) :
    Preassigned K (fun i => M.panel.law (n i)) J F ↔
      IdentifiedAlong M.panel F n ∧
      (∀ p q, F p ≠ F q → Tendsto (fun i => total (K i)) atTop atTop) ∧ FitsQuestions J F := by
  classical
  by_cases h : ∀ p q, F p = F q
  · have hm : FitsQuestions J F := fun k _ =>
      ⟨fun _ _ => 0, fun _ => continuous_const, fun p q _ => h p q⟩
    refine ⟨fun _ => ⟨fun p q _ => h p q, fun p q hn => (hn (h p q)).elim, hm⟩, fun _ => ?_⟩
    let p : ProbabilityMeasure W := Classical.arbitrary _
    refine ⟨fun _ _ => Channel.ofDet fun _ => false, fun _ _ => Classical.arbitrary _,
      fun _ _ => F p, fun ε hε δ hδ => .of_forall fun i μ => ?_⟩
    simp [Experiments.error, h p μ, ProbDist.chance, hε.not_ge, ProbDist.expect_const, hδ.le]
  push Not at h
  obtain ⟨p, q, hn⟩ := h
  rw [← prepared_iff_preassigned hc hf hn, prepared_iff hc hf hn]
  exact ⟨fun h => ⟨h.1, fun _ _ _ => h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.1 p q hn, h.2.2⟩⟩

theorem identified_of_actions (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures W).Affine (fun μ => u i μ a))
    (h : AdaptiveActions K (fun i => M.panel.law (n i)) u) (hf : Continuous F)
    (hg : FromGaps u F) : IdentifiedAlong M.panel F n ∧
      (∀ p q, F p ≠ F q → Tendsto (fun i => total (K i)) atTop atTop) := by
  have hp := affine_population (fun i => M.rows (n i))
  obtain ⟨T, hT⟩ := h.raw hp hu ha hf hg
  have hC : Panel.Consistent M.panel (n := n) (N := N) F T := hT
  exact ⟨hC.along, fun _ _ hn => h.grows hp hu ha hg hn⟩

theorem prepared_actions_target [∀ i, Finite (J i)] (hc : M.ContinuousRows)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures W).Affine (fun μ => u i μ a))
    (hf : Continuous F) (he : ∀ p q, F p = F q ↔ gapProfile u p = gapProfile u q) :
    PreparedActions K (fun i => M.panel.law (n i)) J u ↔
      Preassigned K (fun i => M.panel.law (n i)) J F := by
  let _ : ∀ i, Fintype (J i) := fun _ => Fintype.ofFinite _
  refine ⟨fun h => ?_, fun h => (h.actions_of hu ha hf (fun x y => (he x y).mp)).prepared⟩
  have hg := fromGaps_of_eq fun p q => (he p q).mpr
  obtain ⟨ht, hw⟩ := identified_of_actions hu ha h.adaptive hf hg
  exact (preassigned_criterion hc hf).mpr ⟨ht, hw,
    fits_actions (L := K) (fun i => M.rows (n i))
      (fun i a => (continuous_apply a).comp (hc.regular (n i))) hu ha h hf hg⟩

theorem prepared_actions_assigned [∀ i, Finite (J i)] (hc : M.ContinuousRows)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures W).Affine (fun μ => u i μ a)) :
    PreparedActions K (fun i => M.panel.law (n i)) J u ↔
      AssignedActions K (fun i => M.panel.law (n i)) J u := by
  let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  obtain ⟨g, hg, he⟩ := countable_coordinates (continuous_gapProfile hu)
  refine ⟨fun h => ?_, AssignedActions.prepared⟩
  exact ((prepared_actions_target hc hu ha hg he).mp h).actions_of hu ha hg
    (fun x y => (he x y).mp)

theorem prepared_actions_iff [∀ i, Fintype (J i)] (hc : M.ContinuousRows)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures W).Affine (fun μ => u i μ a)) :
    PreparedActions K (fun i => M.panel.law (n i)) J u ↔
      IdentifiedAlong M.panel (gapProfile u) n ∧
      (∀ p q, gapProfile u p ≠ gapProfile u q → Tendsto (fun i => total (K i)) atTop atTop) ∧
      FitsQuestions J (gapProfile u) := by
  let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  obtain ⟨g, hg, he⟩ := countable_coordinates (continuous_gapProfile hu)
  rw [prepared_actions_target hc hu ha hg he, preassigned_criterion hc hg, FitsQuestions.congr he]
  simp only [IdentifiedAlong, ne_eq, he]

theorem adaptive_actions_iff (hc : M.ContinuousRows)
    (hu : ∀ i a, Continuous (fun μ => u i μ a))
    (ha : ∀ i a, (mixtures W).Affine (fun μ => u i μ a)) :
    AdaptiveActions K (fun i => M.panel.law (n i)) u ↔
      IdentifiedAlong M.panel (gapProfile u) n ∧
      (∀ p q, gapProfile u p ≠ gapProfile u q → Tendsto (fun i => total (K i)) atTop atTop) := by
  let _ : MetricSpace (ℕ → ℝ) := PiCountable.metricSpace
  obtain ⟨g, hg, he⟩ := countable_coordinates (continuous_gapProfile hu)
  constructor
  · intro h
    obtain ⟨ht, hw⟩ := identified_of_actions hu ha h hg (fromGaps_of_eq fun p q => (he p q).mpr)
    exact ⟨fun p q h => (he p q).mp (ht p q h), fun p q hn => hw p q (mt (he p q).mp hn)⟩
  intro h
  have hq : FitsQuestions (fun i => Fin (i+1)) (gapProfile u) := by
    intro k hk
    exfalso
    obtain ⟨i, hi, hi'⟩ := (hk.and_eventually (eventually_ge_atTop k)).exists
    simp only [Fintype.card_fin] at hi
    omega
  exact ((prepared_actions_iff hc hu ha (J := fun i => Fin (i+1))).mpr
    ⟨h.1, h.2, hq⟩).adaptive

end Rati.SLT.BinaryEvidence.HistoryModel
