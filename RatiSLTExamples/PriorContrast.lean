/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelBayesCriterion
import RatiSLTExamples.OneAction

/-! # Pointwise recovery and irreducible posterior risk in the same design

At two actions per person every two distinct populations can
be tested, and a countably supported prior recovers its true
population. Yet a fixed atomless prior can keep Bayes squared
loss on the third moment above any prescribed level below 1 / 16.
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

theorem twoActions_atomic (hπ : CountablePrior π) (hg : BoundedReport g) :
    VanishingRisk twoActions.family π g := by
  refine (vanishingRisk_iff_atoms hπ hg).mpr fun x y _ _ h => ?_
  exact twoActions_pair (fun he => h (congrArg g he))

/-- Even the exact population receives posterior mass tending
to one in expectation at each atom of the prior. -/
theorem twoActions_atom_mass (hπ : CountablePrior π) (hw : 0 < π {μ}) :
    Tendsto (fun i => (twoActions.experiments i μ).expect
      ((twoActions.family i).answerMass π id μ)) atTop (𝓝 1) :=
  expected_answerMass hπ hw (measurableSet_singleton μ) fun _ _ _ _ h => twoActions_pair h

theorem oneAction_third_atomic (hπ : CountablePrior π) :
    VanishingRisk oneAction.family π (moment 3) := by
  exact (moment_atomic_iff oneAction_vanish (by decide : 0 < 3)).mpr
    ((oneAction_testable 3).mpr (by decide)) π inferInstance hπ

/-- One third at x and two thirds at -x / 2. -/
def skewPair (x : Signal) : Population :=
  let y : Signal := ⟨-x.val / 2, by
    have hx := abs_le.mp (signal_bound x)
    constructor <;> linarith⟩
  populationMix ⟨Measure.dirac x, inferInstance⟩ ⟨Measure.dirac y, inferInstance⟩
    (u := 1 / 3) (v := 2 / 3) (by norm_num) (by norm_num) (by norm_num)

theorem skewPair_moment (x : Signal) (j : ℕ) :
    moment j (skewPair x) = (1 / 3) * x.val ^ j + (2 / 3) * (-x.val / 2) ^ j := by
  dsimp only [moment, skewPair]
  erw [populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
  simp [populationMean, power]

theorem third_extremes :
    ∃ μ ν : Population, MatchBelow 3 μ ν ∧ moment 3 μ = -1 / 4 ∧ moment 3 ν = 1 / 4 := by
  let x : Signal := ⟨-1, by constructor <;> norm_num⟩
  let y : Signal := ⟨1, by constructor <;> norm_num⟩
  refine ⟨skewPair x, skewPair y, fun j hj => ?_, ?_, ?_⟩
  · interval_cases j <;> norm_num [skewPair_moment, x, y]
  · norm_num [skewPair_moment, x]
  norm_num [skewPair_moment, y]

theorem third_diffuse (hs : Vanishing S) (hm : ∀ᶠ i in atTop, S.m i < 3)
    {c : ℝ} (hc : c < 1 / 16) :
    ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      ∀ᶠ i in atTop, c ≤ (S.family i).bayesLoss (π : Measure Population) (moment 3) := by
  obtain ⟨μ, ν, ha, hl, hr⟩ := third_extremes
  obtain ⟨π, hπ, ht⟩ := ha.short_risk (by decide) hs (continuous_moment 3)
    (by rw [hl, hr]; norm_num) (c := c) (by rw [hl, hr]; linarith)
  exact ⟨π, hπ, (ht.and hm).mono fun _ h => h.1 h.2⟩

theorem twoActions_diffuse {c : ℝ} (hc : c < 1 / 16) :
    ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      ∀ᶠ i in atTop, c ≤ (twoActions.family i).bayesLoss (π : Measure Population) (moment 3) :=
  third_diffuse twoActions_vanish (Eventually.of_forall fun _ => Nat.lt_succ_self 2) hc

theorem oneAction_diffuse {c : ℝ} (hc : c < 1 / 16) :
    ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      ∀ᶠ i in atTop, c ≤ (oneAction.family i).bayesLoss (π : Measure Population) (moment 3) :=
  third_diffuse oneAction_vanish (Eventually.of_forall fun _ => (by decide : 1 < 3)) hc

end Rati.SLT.DiscountProbe.FreshPanel
