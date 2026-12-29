/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AnswerMass
import RatiSLT.PopulationPriors
import RatiSLT.TestableOrders

/-! # Learning from fresh panels under countable priors

The moments that suffice for vanishing decision risk under every
countable prior are precisely those admitting sufficiently powerful
tests. The record-length constraint for a general prior is stronger.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Population → ℝ}
variable {π : Measure Population} [IsProbabilityMeasure π]

theorem atomic_iff_testable (hs : Vanishing S) (hg : Continuous g) :
    (∀ π : Measure Population, IsProbabilityMeasure π → CountablePrior π →
      VanishingRisk S.family π g) ↔ FromMoments (Testable S) g :=
  (atomic_iff_separates (.of_continuous hg)).trans (separates_iff_testable hs hg)

theorem moment_atomic_iff (hs : Vanishing S) (hk : 0 < k) :
    (∀ π : Measure Population, IsProbabilityMeasure π → CountablePrior π →
      VanishingRisk S.family π (moment k)) ↔ Testable S k :=
  (atomic_iff_testable hs (continuous_moment k)).trans
    ((exact_iff_testable hs (continuous_moment k)).symm.trans (moment_testable_iff hs hk))

/-- Expected posterior mass of the entire correct answer class.
The answer space need not be countable or discrete. -/
theorem countable_answer_mass {D : Type*} [TopologicalSpace D] [T1Space D]
    {F : Population → D} (hs : Vanishing S) (hf : Continuous F)
    (h : FromMoments (Testable S) F) (hc : CountablePrior π) (hw : 0 < π {μ}) :
    Tendsto (fun i => (S.experiments i μ).expect ((S.family i).answerMass π F μ))
      atTop (𝓝 1) :=
  expected_answerMass hc hw (isClosed_singleton.preimage hf).measurableSet
    (fun _ _ _ _ => h.separates hs _ _)

/-- The stronger condition on the available moments always
suffices, even for a prior with no atoms. -/
theorem bayes_of_available (hs : Vanishing S) (hg : Continuous g)
    (ha : FromMoments (Available S) g) : VanishingRisk S.family π g := by
  obtain ⟨_, hc⟩ := (consistent_iff_available hs hg).mpr ha
  exact vanishingRisk_of_consistent (.of_continuous hg) hc

end Rati.SLT.DiscountProbe.FreshPanel
