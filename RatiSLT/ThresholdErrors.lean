/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FrequencyRisk

/-! # Frequency and disagreement with a noiseless cutoff

At a given fraction, accept and miss are probabilities over
the data. Their integrals give the two error probabilities
when the fraction itself is uniform.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

abbrev atFraction (P : unitInterval → ProbDist A ℝ) (t : ℝ) :=
  P (projIcc (0 : ℝ) 1 zero_le_one t)

def leftError (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (t : ℝ) :=
  ∫ y in (0 : ℝ)..t, miss (atFraction P y) f

def rightError (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (t : ℝ) :=
  ∫ y in t..(1 : ℝ), accept (atFraction P y) f

def disagreement (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (t : ℝ) :=
  leftError P f t + rightError P f t

theorem leftError_nonneg (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (ht : 0 ≤ t) :
    0 ≤ leftError P f t :=
  intervalIntegral.integral_nonneg ht fun _ _ => miss_nonneg _ _

theorem rightError_nonneg (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (ht : t ≤ 1) :
    0 ≤ rightError P f t :=
  intervalIntegral.integral_nonneg ht fun _ _ => accept_nonneg _ _

theorem accept_at (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool) :
    Continuous fun y => accept (atFraction P y) f :=
  (accept_continuous hc f).comp continuous_projIcc

theorem miss_at (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool) :
    Continuous fun y => miss (atFraction P y) f := by
  have hh : (fun y => miss (atFraction P y) f) =
      fun y => 1 - accept (atFraction P y) f := by
    funext y
    linarith only [accept_add_miss (atFraction P y) f]
  rw [hh]
  exact continuous_const.sub (accept_at hc f)

theorem integral_unit (g : unitInterval → ℝ) :
    (∫ u, g u) = ∫ y in (0 : ℝ)..1, g (projIcc (0 : ℝ) 1 zero_le_one y) := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype measurableSet_Icc]
  exact integral_congr_ae (Eventually.of_forall fun u => by
    exact congrArg g (projIcc_of_mem _ u.property).symm)

theorem frequency_errors (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool) (t : ℝ) :
    frequency P f - t = rightError P f t - leftError P f t := by
  have hh : (∫ y in (0 : ℝ)..t, accept (atFraction P y) f) + leftError P f t = t := by
    rw [leftError, ← intervalIntegral.integral_add ((accept_at hc f).intervalIntegrable _ _)
      ((miss_at hc f).intervalIntegrable _ _)]
    simp [accept_add_miss, intervalIntegral.integral_const]
  have he : (∫ y in (0 : ℝ)..t, accept (atFraction P y) f) + rightError P f t =
      frequency P f := by
    rw [rightError, intervalIntegral.integral_add_adjacent_intervals
      ((accept_at hc f).intervalIntegrable _ _) ((accept_at hc f).intervalIntegrable _ _),
      frequency, integral_unit]
  linarith only [hh, he]

end Rati.SLT.Switch
