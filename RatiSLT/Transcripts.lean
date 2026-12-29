/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QueryTable

/-! # Identification from a single noisy stream of choices

The query sequence is fixed before observing any answers. Below a
one-half upper error rate a corrupted transcript determines the full
magnitude law. At the threshold every pair has a common transcript.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω Ω' : Type*} {H K : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {Y : RationalSignal → ℕ → Ω' → Bool}
  {ω : Ω} {η : Ω'}
open Rati.Learning Rati.Learning.BinaryReports

variable {S : ℕ → DecisionQuery} {Z : ℕ → Bool}

def decisionStream (S : ℕ → DecisionQuery) (H : RationalSignal → ProbePlan)
    (X : RationalSignal → ℕ → Ω → Bool) (ω : Ω) (μ : Measure ℝ) :=
  transcript S (queryTable H X ω μ)

theorem decision_schedule : ∃ S : ℕ → DecisionQuery, DominantBlocks S := by
  have h : Nonempty RationalSignal := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  exact DominantBlocks.exists_schedule _

theorem stream_of_magnitude (he : magnitudeLaw μ = magnitudeLaw ν) :
    decisionStream S H X ω μ = decisionStream S H X ω ν := by
  rw [decisionStream, decisionStream, table_of_magnitude he]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hm : μ ProductModel.unitInterval = 1) (hn : ν ProductModel.unitInterval = 1)
  (hs : DominantBlocks S) (hx : IdentifiesCosts H X ω) (hy : IdentifiesCosts K Y η)
include hm hn hs hx hy

theorem stream_separation (he : magnitudeLaw μ ≠ magnitudeLaw ν) (hε : ε < 1) :
    ∃ᶠ n in atTop, ε * n <
      errors (decisionStream S H X ω μ) (decisionStream S K Y η ν) n := by
  obtain ⟨i, hi⟩ := distinguishing_query hm hn hx hy he
  exact frequent_errors hs hi hε

/-- The two upper error rates may differ. The histories and plans may too. -/
theorem robust_identification (ha : Fits Z (decisionStream S H X ω μ) p)
    (hb : Fits Z (decisionStream S K Y η ν) q) (hp : p + q < 1) :
    magnitudeLaw μ = magnitudeLaw ν :=
  table_identifies hm hn hx hy (agreement hs ha hb hp)

omit hy in
theorem stream_equal_iff :
    decisionStream S H X ω μ = decisionStream S H X ω ν ↔
      magnitudeLaw μ = magnitudeLaw ν := by
  refine ⟨fun he => ?_, stream_of_magnitude⟩
  refine robust_identification (q := 0) hm hn hs hx hx (Fits.same _) ?_ (by norm_num)
  rw [he]
  exact Fits.same _

omit hy in
theorem common_transcript_iff (hp : 0 ≤ p) :
    (∃ Z, Fits Z (decisionStream S H X ω μ) p ∧ Fits Z (decisionStream S H X ω ν) p) ↔
      magnitudeLaw μ = magnitudeLaw ν ∨ 1 / 2 ≤ p := by
  constructor
  · rintro ⟨Z, ha, hb⟩
    rcases le_or_gt (1 / 2) p with hh | hh
    · exact Or.inr hh
    exact Or.inl (robust_identification hm hn hs hx hx ha hb (by linarith only [hh]))
  rintro (he | hh)
  · rw [stream_of_magnitude he]
    exact ⟨_, (Fits.same _).mono hp, (Fits.same _).mono hp⟩
  obtain ⟨ha, hb⟩ := half_possible (decisionStream S H X ω μ) (decisionStream S H X ω ν)
  exact ⟨_, ha.mono hh, hb.mono hh⟩

end Rati.SLT.DiscountProbe.ProbePlan
