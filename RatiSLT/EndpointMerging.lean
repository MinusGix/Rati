/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointConcentration
import Rati.Learning.FrequentEvents

/-! # Merging posteriors with conflicting decisions

A shared atom with a separating endpoint scale gives merging
in expected total variation under data from the atom. With
prices diverging this is compatible with opposite decisions
on a set of histories of probability approaching one.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {x : W} {K : W → ℝ} {T : ℕ → ℝ} {π ν : Measure W}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] {l m : ℝ}

omit [MeasurableSingletonClass W] in
theorem posteriorTV_nonneg {A : Type*} [Fintype A] (Q : LawFamily W A)
    (π ν : Measure W) [IsProbabilityMeasure π] [IsProbabilityMeasure ν] (y : A) :
    0 ≤ Q.posteriorTV π ν y :=
  (abs_nonneg _).trans (Q.le_posteriorTV π ν MeasurableSet.empty y)

theorem EndpointScale.variation_zero (he : EndpointScale P x K T)
    (hx : ∀ w, w ≠ x → 0 < K w) (hp : 0 < π.real {x}) (hq : 0 < ν.real {x}) :
    Tendsto (fun n => ((P n).law x).expect ((P n).posteriorTV π ν)) atTop (𝓝 0) := by
  have ht := (he.outside_zero hx hp).add (he.outside_zero hx hq)
  rw [add_zero] at ht
  refine squeeze_zero (fun n => Finset.sum_nonneg fun _ _ => mul_nonneg
    (((P n).law x).nonneg _) ((P n).posteriorTV_nonneg π ν _)) ?_ ht
  intro n
  rw [← ProbDist.expect_add, ProbDist.expect, ProbDist.expect]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases (((P n).law x).nonneg y).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  have hn (ρ : Measure W) [IsProbabilityMeasure ρ] : 0 ≤ (P n).outside ρ x y :=
    ((P n).posteriorEvent_mem ρ (measurableSet_singleton x).compl y).1
  exact mul_le_mul_of_nonneg_left (((P n).posteriorTV_le_max hp hq h).trans
    (max_le (le_add_of_nonneg_right (hn _)) (le_add_of_nonneg_left (hn _)))) h.le

theorem EndpointScale.merge_on (he : EndpointScale P x K T)
    (hx : ∀ w, w ≠ x → 0 < K w) (hp : 0 < π.real {x}) (hq : 0 < ν.real {x})
    {A : ∀ n, Y n → Prop}
    (ht : Tendsto (fun n => ((P n).law x).chance (A n)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((P n).law x).chance (fun y =>
      (P n).posteriorTV π ν y < ε ∧ A n y)) atTop (𝓝 1) :=
  ProbDist.chance_small_and ht (fun n => (P n).posteriorTV_nonneg π ν)
    (he.variation_zero hx hp hq) hε

end Rati.SLT.LawFamily
