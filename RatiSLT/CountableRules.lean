/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CountableMixture

/-! # The two countable quantifiers for decision rules

A countable menu covering every prior must contain a single
rule covering them all. Conversely, if each prior has a
successful policy, any countable list of priors admits one
successful policy. No endpoint assumption is needed.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}
variable {S : Set (ProbabilityMeasure W)}

def LearnsAt (P : ∀ n, LawFamily W (Y n)) (d : ∀ n, Y n → ProbDist Bool ℝ)
    (C : ℕ → ℝ) (ρ : ProbabilityMeasure W) : Prop :=
  Tendsto (fun n => D.ruleRisk (P n) (ρ : Measure W) (d n) (C n)) atTop (𝓝 0)

theorem countable_menu (P : ∀ n, LawFamily W (Y n)) (C : ℕ → ℝ)
    (hS : ∀ ρ : ℕ → ProbabilityMeasure W, (∀ j, ρ j ∈ S) → geometricMixture ρ ∈ S)
    (q : ℕ → ∀ n, Y n → ProbDist Bool ℝ) :
    (∀ σ ∈ S, ∃ j, D.LearnsAt P (q j) C σ) ↔
      ∃ j, ∀ σ ∈ S, D.LearnsAt P (q j) C σ := by
  refine ⟨fun h => ?_, fun ⟨j, hj⟩ σ hσ => ⟨j, hj σ hσ⟩⟩
  by_contra! hn
  choose ρ hρ hh using hn
  obtain ⟨j, hj⟩ := h _ (hS ρ hρ)
  exact hh j (D.component_learns ρ (P := P) (d := q j) (C := C) hj j)

theorem countable_menu_iff (P : ∀ n, LawFamily W (Y n)) (C : ℕ → ℝ)
    (q : ℕ → ∀ n, Y n → ProbDist Bool ℝ) :
    (∀ σ, ∃ j, D.LearnsAt P (q j) C σ) ↔ ∃ j, D.UniversalRule P (q j) C := by
  simpa only [mem_univ, forall_const, LearnsAt, UniversalRule] using
    D.countable_menu P C (S := univ) (fun _ _ => mem_univ _) q

theorem countable_priors_iff (P : ∀ n, LawFamily W (Y n)) (C : ℕ → ℝ) :
    (∀ ρ : ℕ → ProbabilityMeasure W, ∃ d, ∀ j, D.LearnsAt P d C (ρ j)) ↔
      ∀ σ : ProbabilityMeasure W, Tendsto (fun n =>
        (P n).optimalRisk (σ : Measure W) (D.regret (C n))) atTop (𝓝 0) := by
  constructor
  · intro h σ
    obtain ⟨q, hq⟩ := h (fun _ => σ)
    exact D.optimal_of_rule (P := P) (d := q) (hq 0)
  intro h ρ
  let μ : Measure W := geometricMixture ρ
  let d (n) (y : Y n) : ProbDist Bool ℝ :=
    ProbDist.dirac ((P n).posteriorAction μ (D.regret (C n)) y)
  have hd : D.LearnsAt P d C (geometricMixture ρ) :=
    (h (geometricMixture ρ)).congr fun n => (D.mixed_optimum _ _ _).symm
  exact ⟨d, D.component_learns ρ (P := P) (d := d) (C := C) hd⟩

end PricedChoice

end Rati.SLT.LawFamily
