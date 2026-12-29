/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorRegret

/-! # Posterior means weighted by the predictive probability

These identities retain the zero terms for impossible records.
An atom of the prior gives a lower bound on each joint moment
of a nonnegative report.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y]
    {π : Measure W} [IsProbabilityMeasure π] {g : W → ℝ}
    (P : LawFamily W Y)

def predictiveMoment (π : Measure W) (g : W → ℝ) (y : Y) :=
  ∫ w, g w * P.law w y ∂π

theorem predictiveMoment_eq (hg : BoundedReport g) (y : Y) :
    P.predictiveMoment π g y = P.average π y * P.posterior π g y := by
  rw [mul_comm]
  simpa only [predictiveMoment, average_apply, posterior, PosteriorRisk.report, setIntegral_univ]
    using ((hg.moments (π := π) P y).mean_mul).symm

theorem predictiveMoment_integrable (hg : BoundedReport g) (y : Y) :
    Integrable (fun w => g w * P.law w y) π :=
  integrableOn_univ.mp (hg.moments P y).first

theorem sum_predictiveMoment (hg : BoundedReport g) :
    ∑ y, P.predictiveMoment π g y = ∫ w, g w ∂π := by
  simp only [predictiveMoment, ← integral_finsetSum _ (fun y _ =>
    P.predictiveMoment_integrable (π := π) hg y), ← Finset.mul_sum, ProbDist.sum_eq_one,
    mul_one]

theorem posterior_nonnegative (π : Measure W) (hn : ∀ w, 0 ≤ g w) (y : Y) :
    0 ≤ P.posterior π g y := by
  simp only [posterior, PosteriorRisk.report, posteriorMean, setIntegral_univ]
  exact div_nonneg (integral_nonneg fun w => mul_nonneg (hn w) ((P.law w).nonneg y))
    (integral_nonneg fun w => (P.law w).nonneg y)

variable [MeasurableSingletonClass W]

theorem atom_le_moment (hg : BoundedReport g) (hn : ∀ w, 0 ≤ g w) (x : W) (y : Y) :
    π.real {x} * P.law x y * g x ≤ P.predictiveMoment π g y := by
  have hh := integral_mono_measure (Measure.restrict_le_self (μ := π) (s := {x}))
    (.of_forall fun w => mul_nonneg (hn w) ((P.law w).nonneg y))
    (P.predictiveMoment_integrable hg y)
  rw [integral_singleton, smul_eq_mul, mul_comm (g x), ← mul_assoc] at hh
  exact hh

theorem atom_le_average (π : Measure W) [IsProbabilityMeasure π] (x : W) (y : Y) :
    π.real {x} * P.law x y ≤ P.average π y := by
  rw [← smul_eq_mul, ← integral_singleton (fun w => P.law w y)]
  exact integral_mono_measure Measure.restrict_le_self (.of_forall fun w => (P.law w).nonneg y)
    (P.integrable π y)

theorem moment_above_atom (hg : BoundedReport g) {M : ℝ} (hu : ∀ w, g w ≤ M)
    (x : W) (y : Y) : P.predictiveMoment π g y - π.real {x} * P.law x y * g x ≤
      M * (P.average π y - π.real {x} * P.law x y) := by
  have hi := ((P.integrable π y).const_mul M).sub (P.predictiveMoment_integrable hg y)
  have hh := integral_mono_measure (Measure.restrict_le_self (μ := π) (s := {x}))
    (.of_forall fun w => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_right (hu w) ((P.law w).nonneg y))) hi
  rw [integral_singleton, smul_eq_mul, integral_sub ((P.integrable π y).const_mul M)
    (P.predictiveMoment_integrable hg y), integral_const_mul] at hh
  rw [predictiveMoment, average_apply]
  linarith only [hh]

end Rati.SLT.LawFamily
