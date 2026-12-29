/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceTest

/-! # Resolution at a specified confidence level

The same deterministic test works for every alternative and
every prior. The converse allows any randomized test, with a
different test at every sample size.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SampleConversion.Rare

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}

/-- Inverse resolution R for miss probability at most exp(-U). -/
structure ConfidenceScale (P : ∀ n, LawFamily W (Y n)) (x : W)
    (K : W → ℝ) (U R : ℕ → ℝ) : Prop where
  confidence : Tendsto U atTop atTop
  precision : Tendsto R atTop atTop
  measurable : Measurable K
  nonneg : ∀ w, 0 ≤ K w
  positive : ∀ n y, 0 < (P n).law x y
  local_bound : ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ w, K w ≤ (c * R n)⁻¹ →
    secondMoment ((P n).law w) ((P n).law x) ≤ exp (U n / 2)
  tilts : ∃ b : ℝ, ∀ᶠ n in atTop,
    ∃ f, Tilt (P n) x K (U n * R n) (exp (b * U n)) f

theorem ConfidenceScale.necessary (h : ConfidenceScale P x K U R) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, ∀ d : Y n → ProbDist Bool ℝ,
      1 - (P n).uptake d x ≤ exp (-U n) →
      ∀ w, K w ≤ (c * R n)⁻¹ → 1 / 2 ≤ (P n).uptake d w := by
  obtain ⟨c, hc, hh⟩ := h.local_bound
  have he := Real.tendsto_exp_atTop.comp (h.confidence.atTop_div_const zero_lt_two)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hh, he.eventually (eventually_ge_atTop 4)] with n hn hu d hd w hw
  exact uptake_of_confidence (h.positive n) d hu hd (hn w hw)

theorem ConfidenceScale.attainable (h : ConfidenceScale P x K U R) :
    ∃ (d : ∀ n, Y n → Bool) (M : ℝ), 0 < M ∧ ∀ᶠ n in atTop,
      1 - (P n).uptake (fun y => ProbDist.dirac (d n y)) x ≤ exp (-U n) ∧
      ∀ w, (P n).uptake (fun y => ProbDist.dirac (d n y)) w ≤ M * exp (-(R n * K w)) := by
  classical
  obtain ⟨b, hb⟩ := h.tilts
  let f (n) : Y n → ℝ := if he : ∃ g, Tilt (P n) x K (U n * R n) (exp (b * U n)) g
    then he.choose else fun _ => 0
  let d (n) (y : Y n) := decide (exp (-((b + 1) * U n)) ≤ f n y)
  refine ⟨d, exp (b + 1), exp_pos _, ?_⟩
  filter_upwards [hb, h.confidence.eventually (eventually_ge_atTop 1)] with n hn hu
  have ht : Tilt (P n) x K (U n * R n) (exp (b * U n)) (f n) := by
    simpa only [f, dite_eq_left hn] using hn.choose_spec
  exact ht.confidence hu

end Rati.SLT.LawFamily
