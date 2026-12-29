/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointMerging

/-! # The Bayes factor on records from a common atom

For two competing priors the likelihood ratio of their prior
predictive laws tends to the ratio of their atom masses. The
finite bound relates its error to posterior total variation.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {x : W} {K : W → ℝ} {T : ℕ → ℝ} {π ν : Measure W}
    [IsProbabilityMeasure π] [IsProbabilityMeasure ν] {l m : ℝ}

theorem bayesFactor_bound {A : Type*} [Fintype A] (Q : LawFamily W A)
    (hp : 0 < π.real {x}) (hq : 0 < ν.real {x}) {y : A} (hy : 0 < Q.law x y)
    (hl : Q.outside π x y < 1 / 2) :
    |Q.average π y / Q.average ν y - π.real {x} / ν.real {x}| ≤
      2 * (π.real {x} / ν.real {x}) * Q.posteriorTV π ν y := by
  have ha := Q.average_pos_of_atom hq hy
  have hb : Q.average π y / Q.average ν y * (1 - Q.outside π x y) =
      π.real {x} / ν.real {x} * (1 - Q.outside ν x y) := by
    rw [div_mul_eq_mul_div, Q.outside_identity, div_eq_iff ha.ne', mul_assoc,
      mul_comm (1 - _), Q.outside_identity, ← mul_assoc, div_mul_cancel₀ _ hq.ne']
  have hh : (Q.average π y / Q.average ν y - π.real {x} / ν.real {x}) *
      (1 - Q.outside π x y) =
      π.real {x} / ν.real {x} * (Q.outside π x y - Q.outside ν x y) := by
    rw [sub_mul, hb]
    ring
  have hpq := div_pos hp hq
  have h := congrArg abs hh
  rw [abs_mul, abs_mul, abs_of_pos hpq, abs_of_pos (by linarith : 0 < 1 - Q.outside π x y)] at h
  have he : |Q.outside π x y - Q.outside ν x y| ≤ Q.posteriorTV π ν y :=
    Q.le_posteriorTV π ν (measurableSet_singleton x).compl y
  linarith only [h, mul_le_mul_of_nonneg_left he hpq.le,
    mul_le_mul_of_nonneg_left hl.le
      (abs_nonneg (Q.average π y / Q.average ν y - π.real {x} / ν.real {x}))]

theorem EndpointScale.factor_and_merge_on (he : EndpointScale P x K T)
    (hx : ∀ w, w ≠ x → 0 < K w) (hp : 0 < π.real {x}) (hq : 0 < ν.real {x})
    {A : ∀ n, Y n → Prop}
    (ht : Tendsto (fun n => ((P n).law x).chance (A n)) atTop (𝓝 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => ((P n).law x).chance (fun y =>
      |(P n).average π y / (P n).average ν y - π.real {x} / ν.real {x}| < ε ∧
        (P n).posteriorTV π ν y < ε ∧ A n y)) atTop (𝓝 1) := by
  have hh := ProbDist.chance_small_and ht
    (fun n y => ((P n).posteriorEvent_mem π (measurableSet_singleton x).compl y).1)
    (he.outside_zero hx hp) (half_pos zero_lt_one)
  have hr := mul_pos zero_lt_two (div_pos hp hq)
  refine ProbDist.chance_one_of_imp
    (he.merge_on hx hp hq hh (lt_min hε (div_pos hε hr))) ?_
  rintro n y hy ⟨hu, hl, ha⟩
  have hv := lt_min_iff.mp hu
  exact ⟨((P n).bayesFactor_bound hp hq hy hl).trans_lt ((lt_div_iff₀' hr).mp hv.2), hv.1, ha⟩

end Rati.SLT.LawFamily
