/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CountableScreen
import RatiSLT.CountableRules

/-! # Combining learners using a common endpoint

One deterministic rule covers everything learned by any of a
countable list of randomized rules, over all priors charging a
common endpoint and all diverging prices. No closure under
mixtures is assumed. This allows a different price per prior.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W]
    (D : PricedChoice W) {C : ℕ → ℝ} {c : ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
variable [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]

omit [MeasurableSingletonClass W] in
theorem weightedUse_twice {A : Type*} [Fintype A] (Q : LawFamily W A)
    (π : Measure W) [IsProbabilityMeasure π] {d e : A → ProbDist Bool ℝ}
    (h : ∀ y, d y true ≤ 2 * e y true) :
    D.weightedUse Q π d ≤ 2 * D.weightedUse Q π e := by
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight (π := π)
  rw [weightedUse, weightedUse, ← integral_const_mul]
  refine integral_mono (Q.integrable_law_expect _ (fun y => d y true))
    ((Q.integrable_law_expect _ (fun y => e y true)).const_mul _) fun w => ?_
  exact ((Q.law w).expect_mono h).trans_eq ((Q.law w).expect_const_mul _ _)

theorem screen_learns (hp : 0 < π.real {D.endpoint}) (hc : Tendsto C atTop atTop)
    {d e : ∀ n, Y n → ProbDist Bool ℝ}
    (ht : Tendsto (fun n => (P n).uptake (d n) D.endpoint) atTop (𝓝 1))
    (hs : ∀ᶠ n in atTop, ∀ y, d n y true ≤ 2 * e n y true)
    (he : Tendsto (fun n => D.ruleRisk (P n) π (e n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => D.ruleRisk (P n) π (d n) (C n)) atTop (𝓝 0) := by
  have h := (D.weightedUse_of_learning P π e hc he).const_mul 2
  rw [mul_zero] at h
  refine (D.rule_learns_iff _ _ _ hc hp).mpr ⟨ht, squeeze_zero' ?_ ?_ h⟩
  · filter_upwards [hc.eventually (eventually_ge_atTop 0)] with n hn
    exact mul_nonneg hn (D.weightedUse_nonneg _ _ _)
  filter_upwards [hc.eventually (eventually_ge_atTop 0), hs] with n hn hh
  rw [mul_left_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (D.weightedUse_twice _ _ hh) hn

theorem countable_adaptation (P : ∀ n, LawFamily W (Y n))
    (q : ℕ → ∀ n, Y n → ProbDist Bool ℝ) :
    ∃ d : ∀ n, Y n → Bool, ∀ (ρ : ProbabilityMeasure W) (C : ℕ → ℝ),
      0 < (ρ : Measure W).real {D.endpoint} → Tendsto C atTop atTop →
      (∃ j, D.LearnsAt P (q j) C ρ) →
      D.LearnsAt P (fun n y => ProbDist.dirac (d n y)) C ρ := by
  classical
  let H j := Tendsto (fun n => (P n).uptake (q j n) D.endpoint) atTop (𝓝 1)
  let r j := if H j then q j else (fun _ _ => ProbDist.dirac true)
  have hr (j) : Tendsto (fun n => (P n).uptake (r j n) D.endpoint) atTop (𝓝 1) := by
    by_cases h : H j
    · simpa only [r, ite_eq_left h] using show H j from h
    simp [r, h, uptake, ProbDist.dirac_apply, ProbDist.expect_const]
  obtain ⟨d, hd, hq⟩ := countable_screen r hr
  refine ⟨d, ?_⟩
  rintro ρ C hp hc ⟨j, hj⟩
  have hh : H j := D.uptake_of_learning P (ρ : Measure W) (q j) hp hj
  have hu := hq j
  simp only [r, ite_eq_left hh] at hu
  exact D.screen_learns hp hc hd hu hj

theorem countable_targets (P : ∀ n, LawFamily W (Y n))
    (ρ : ℕ → ProbabilityMeasure W) (C : ℕ → ℕ → ℝ)
    (hp : ∀ j, 0 < (ρ j : Measure W).real {D.endpoint})
    (hc : ∀ j, Tendsto (C j) atTop atTop)
    (h : ∀ j, ∃ q, D.LearnsAt P q (C j) (ρ j)) :
    ∃ d : ∀ n, Y n → Bool, ∀ j,
      D.LearnsAt P (fun n y => ProbDist.dirac (d n y)) (C j) (ρ j) := by
  choose q hq using h
  obtain ⟨d, hd⟩ := D.countable_adaptation P q
  exact ⟨d, fun j => hd (ρ j) (C j) (hp j) (hc j) ⟨j, hq j⟩⟩

end PricedChoice

end Rati.SLT.LawFamily
