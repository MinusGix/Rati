/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CommonDecisions
import RatiSLT.PopulationQuestions

/-!
# The exact question budget for histories

In nested records, each identified continuous mean admits a
bounded score to any fixed accuracy. If total strength grows,
a finite list of such scores can be transmitted together.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

open Panel BinaryLink LawFamily

variable {W D : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [MetricSpace D] {F : ProbabilityMeasure W → D} {p q : ProbabilityMeasure W}
    {M : HistoryModel W} {n N : ℕ → ℕ} {k : ℕ}
    {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}

theorem small_of_identified {g : W → ℝ} (hc : M.ContinuousRows) (hg : Continuous g)
    (h : IdentifiedAlong M.panel (populationMean g) n)
    (hs : Tendsto (fun i => total (K i)) atTop atTop) :
    SmallScores K (fun i => M.panel.law (n i)) (populationMean g) := by
  intro ε hε
  obtain ⟨k, u, a, ha, t, ht⟩ := score_robust hc hg h hε
  have hl := (Real.tendsto_sqrt_atTop.comp hs).const_mul_atTop hε
  filter_upwards [u, hl.eventually (eventually_ge_atTop (∑ w, |t w|))] with i hi hb
  refine ⟨t ∘ M.panel.take hi, fun w => ?_, fun μ => ?_⟩
  · exact (Finset.single_le_sum (f := fun w => |t w|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ (M.panel.take hi w))).trans hb
  have e := ht μ ((M.rows k).population μ) (by rw [dist_self]; exact ha.1.le)
  have eq := congrArg (fun p => ProbDist.expect p t) (M.panel.truncate hi μ)
  simp only [ProbDist.expect_map] at eq
  unfold Function.comp
  rw [eq]
  exact e.le

theorem uniform_of_means [NeZero k] [Nonempty (ProbabilityMeasure W)]
    (hc : M.ContinuousRows) (hf : Continuous F) (h : IdentifiedAlong M.panel F n)
    (hs : Tendsto (fun i => total (K i)) atTop atTop) (hm : FromMeans k F) :
    QuestionsUniform K (fun i => M.panel.law (n i)) (Fin k) F := by
  apply hm.questions hf hs
  intro g hg he
  apply small_of_identified hc hg _ hs
  intro μ ν hu
  exact he μ ν fun ρ t _ => h _ _ fun j hj => population_segment (M.rows j) (hu j hj) ρ t

theorem means_of_sent [Nonempty (ProbabilityMeasure W)] (hc : M.ContinuousRows)
    (hf : Continuous F) {I : ℕ → Type*} [∀ i, Fintype (I i)]
    (h : Survey.Sent M.panel F n I K) (hk : ∃ᶠ i in atTop, Fintype.card (I i) ≤ k) :
    FromMeans k F := by
  obtain ⟨b, q, d, he⟩ := h
  exact fromMeans_subsequence (L := K) (fun i => M.rows (n i))
    (fun i a => (continuous_apply a).comp (hc.regular (n i))) hf b q he hk

theorem sent_finite_iff [NeZero k] (hc : M.ContinuousRows) (hf : Continuous F)
    (hne : F p ≠ F q) :
    Survey.Sent M.panel F n (fun _ => Fin k) K ↔
      IdentifiedAlong M.panel F n ∧ Tendsto (fun i => total (K i)) atTop atTop ∧ FromMeans k F := by
  let _ : Nonempty (ProbabilityMeasure W) := ⟨p⟩
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := (Survey.central_iff hc.regular hf
      (infinite_population_target hf hne)).mp h.central
    exact ⟨ha, hb, means_of_sent hc hf h
      (Eventually.frequently (.of_forall fun _ => (Fintype.card_fin k).le))⟩
  rintro ⟨h, hs, hm⟩
  exact (uniform_of_means hc hf h hs hm).pointwise

end Rati.SLT.BinaryEvidence.HistoryModel
