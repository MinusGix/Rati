/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IndependentProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Finite distributions as probability measures

Use `p.toPMF.toMeasure` when a measure-theoretic result calls for the data law.
On a finite discrete space its integral is Rati's finite expectation.
-/

namespace Rati.Learning.ProbDist

variable {X : Type*} [Fintype X]

/-- A real-valued finite law as a Mathlib probability mass function. -/
noncomputable def toPMF (p : ProbDist X ℝ) : PMF X :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => p.nonneg x), p.sum_eq_one, ENNReal.ofReal_one])

@[simp]
theorem toPMF_apply (p : ProbDist X ℝ) (x : X) : p.toPMF x = ENNReal.ofReal (p x) :=
  rfl

theorem integral_toPMF [MeasurableSpace X] [MeasurableSingletonClass X]
    (p : ProbDist X ℝ) (f : X → ℝ) :
    ∫ x, f x ∂p.toPMF.toMeasure = p.expect f := by
  rw [PMF.integral_eq_sum]
  simp only [toPMF_apply, ENNReal.toReal_ofReal (p.nonneg _), smul_eq_mul, expect]

/-- The finite product agrees with Mathlib's independent product measure. -/
theorem pi_toMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] {Y : ι → Type*}
    [∀ i, Fintype (Y i)] [∀ i, MeasurableSpace (Y i)] [∀ i, MeasurableSingletonClass (Y i)]
    (p : ∀ i, ProbDist (Y i) ℝ) :
    (pi p).toPMF.toMeasure = MeasureTheory.Measure.pi (fun i => (p i).toPMF.toMeasure) := by
  refine MeasureTheory.Measure.ext_of_singleton fun x => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), toPMF_apply, pi_apply,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (p i).nonneg (x i)),
    MeasureTheory.Measure.pi_singleton]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), toPMF_apply]

end Rati.Learning.ProbDist
