/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MeanLinks
import RatiSLT.PopulationAffine

/-!
# Exactly which population decisions need only one common question?

Each person answers the same randomized yes/no question about their
own record. The table can change at every stage and the links may
differ across people. Pointwise consistency for a nonconstant
continuous target is equivalent to uniform achievability through a
single identified population mean.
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

/-- One question per stage, chosen before seeing the responses. -/
def CommonDecision (M : HistoryModel W) (F : ProbabilityMeasure W → D)
    (n : ℕ → ℕ) (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) :=
  OneUniform K (fun i => M.panel.law (n i)) F

omit [MetricSpace W] [CompactSpace W] [BorelSpace W] in
theorem CommonDecision.sent (h : CommonDecision M F n K) :
    Survey.Sent M.panel F n (fun _ => Unit) K := by
  obtain ⟨G, d, hd⟩ := h
  exact ⟨fun i _ => G i, fun _ _ => (), d, hd.consistent⟩

omit [CompactSpace W] in
/-- Equality of record laws is preserved in every background. Hence
identification of F also identifies its unique normalized score. -/
theorem identified_score {g : W → ℝ} (hg : Reads F p q g)
    (h : IdentifiedAlong M.panel F n) : IdentifiedAlong M.panel (populationMean g) n := by
  intro μ ν he
  apply hg.2.eq_iff.mpr
  exact fun ρ t _ => h _ _ fun k hk => population_segment (M.rows k) (he k hk) ρ t

theorem score_of_sent (hc : M.ContinuousRows) (hf : Continuous F) (hne : F p ≠ F q)
    (h : Survey.Sent M.panel F n (fun _ => Unit) K) : ∃! g, Reads F p q g := by
  obtain ⟨G, _, d, hd⟩ := h
  have hs := scalar_replies (fun i => M.rows (n i))
    (fun i a => (continuous_apply a).comp (hc.regular (n i))) K (fun i => G i ())
  exact reads_of_scalar hs hd hf hne

/-- Given any mean that determines the decision, use the common
randomized scoring construction and decode the continuous target. -/
theorem from_score {g : W → ℝ} (hc : M.ContinuousRows) (hg : Reads F p q g)
    (h : IdentifiedAlong M.panel F n) (hs : Tendsto (fun i => total (K i)) atTop atTop) :
    CommonDecision M F n K := by
  let _ : Nonempty (ProbabilityMeasure W) := ⟨p⟩
  obtain ⟨G, l, R, hu⟩ := common_uniform hc hg.1 (identified_score hg h) hs
  have h₁ : OneUniform K (fun i => M.panel.law (n i)) (populationMean g) := ⟨G, _, hu⟩
  exact h₁.transfer (continuous_populationMean hg.1) hg.2.target hg.2.determines

/-- The common question costs exactly one condition beyond the
fully centralized criterion, a factorization through one mean. -/
theorem sent_one_iff (hc : M.ContinuousRows) (hf : Continuous F) (hne : F p ≠ F q) :
    Survey.Sent M.panel F n (fun _ => Unit) K ↔
      IdentifiedAlong M.panel F n ∧ Tendsto (fun i => total (K i)) atTop atTop ∧
      ∃ g, Reads F p q g := by
  let _ : Nonempty (ProbabilityMeasure W) := ⟨p⟩
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := (Survey.central_iff hc.regular hf
      (infinite_population_target hf hne)).mp h.central
    exact ⟨ha, hb, (score_of_sent hc hf hne h).exists⟩
  rintro ⟨h, hs, _, hg⟩
  exact (from_score hc hg h hs).sent

theorem common_decision_iff (hc : M.ContinuousRows) (hf : Continuous F) (hne : F p ≠ F q) :
    CommonDecision M F n K ↔ Survey.Sent M.panel F n (fun _ => Unit) K := by
  refine ⟨CommonDecision.sent, fun h => ?_⟩
  obtain ⟨h, hs, _, hg⟩ := (sent_one_iff hc hf hne).mp h
  exact from_score hc hg h hs

end Rati.SLT.BinaryEvidence.HistoryModel
