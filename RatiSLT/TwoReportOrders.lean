/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportArchive
import RatiSLT.RetainedPrior

/-!
# The classification of fixed two-action archives

The four deterministic gates that retain every order are exactly
the four that work for arbitrary countable lists on fresh panels.
The information requirement is now a divergent series.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {Q : Question}
    {D : Type*} [MetricSpace D] {F : Population → D} {μ ν : Population} {k : ℕ}

theorem Visible.same {j : ℕ} (h : Visible Q k) (hw : width j = width k) :
    Visible Q j := by
  by_cases hk : Even k <;> by_cases hj : Even j
  · simpa only [Visible, ite_eq_left hk, ite_eq_left hj] using h
  · simp [width, hk, hj] at hw
  · simp [width, hk, hj] at hw
  simpa only [Visible, ite_eq_right hk, ite_eq_right hj] using h

theorem Recorded.lower {j : ℕ} (hs : Vanishing (design N d)) (h : Recorded L d Q k)
    (hj : j ≤ k) (hw : width j = width k) : Recorded L d Q j :=
  ⟨(cumulative_iff hs).mp (((cumulative_iff hs).mpr h.1).lower hj hw.le), h.2.same hw⟩

theorem archive_moment_iff (hs : Vanishing (design N d)) (hk : 0 < k) :
    Estimable (accumulated (survey L d Q)) (moment k) ↔ Cumulative L d k ∧ Visible Q k :=
  (archive_iff hs (continuous_moment k)).trans (from_parity_moment_iff (Recorded.lower hs) hk)

theorem archive_gate_moment_iff (hs : Vanishing (design N d)) (hk : 0 < k) :
    Estimable (accumulated (survey L d (Channel.ofDet gate))) (moment k) ↔
      ¬ Summable (fun i => BinaryLink.total (L i) * (d i ^ k) ^ 2) :=
  (archive_moment_iff hs hk).trans (and_iff_left (gate_mixed.visible k))

theorem recorded_all_iff :
    (∀ j, 0 < j → Recorded L d Q j) ↔ mixed Q ∧ ∀ j, 0 < j → Cumulative L d j := by
  refine ⟨fun h => ⟨⟨?_, ?_⟩, fun j hj => (h j hj).1⟩, fun ⟨hm, ht⟩ j hj =>
    ⟨ht j hj, hm.visible j⟩⟩
  · simpa only [Visible, ite_eq_right (by decide : ¬ Even 1)] using (h 1 (by decide)).2
  simpa only [Visible, ite_eq_left (by decide : Even 2)] using (h 2 (by decide)).2

open MeasureTheory.LevyProkhorov

theorem archive_law_iff (hs : Vanishing (design N d)) :
    Estimable (accumulated (survey L d Q)) (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      mixed Q ∧ ∀ j, 0 < j → Cumulative L d j := by
  rw [archive_iff (Q := Q) (L := L) hs probabilityMeasureHomeomorph.continuous,
    from_parity_law_iff (Recorded.lower (L := L) (Q := Q) hs)]
  exact recorded_all_iff

theorem archive_deterministic_iff (b : Row 2 → Bool) (hs : Vanishing (design N d)) :
    Estimable (accumulated (survey L d (Channel.ofDet b)))
      (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      IsGate b ∧ ∀ j, 0 < j → Cumulative L d j := by
  rw [archive_law_iff hs, mixed_iff]

theorem archive_prior_iff {ρ : Measure Population} [IsProbabilityMeasure ρ]
    {g : Population → ℝ} (hs : Vanishing (design N d)) (hg : BoundedReport g) :
    VanishingRisk (archive L d Q) ρ g ↔ AEDetermined ρ (orderFeatures (Recorded L d Q)) g :=
  (recorded_archive hs).prior_iff hg

theorem archive_gate_prior {ρ : Measure Population} [IsProbabilityMeasure ρ]
    {g : Population → ℝ} (hs : Vanishing (design N d)) (hg : BoundedReport g) :
    ArbitrarilySmall (design N d) L ρ g ↔ VanishingRisk (archive L d (Channel.ofDet gate)) ρ g :=
  (gate_mixed.covers hs).prior_feedback_iff hs hg

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
