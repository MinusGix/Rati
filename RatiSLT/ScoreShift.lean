/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreRisk

/-! # Integrated tolerance for a discrete score comparison

A perturbation by at most d can change a test only across a
jump in a window of width 2d. The total integrated error pays
this width once, even if the noise has many atoms.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {p : ProbDist A ℝ} {X : A → ℝ}
    {M b x t u a d K : ℝ}

def stepBand (p : ProbDist A ℝ) (X : A → ℝ) (d t : ℝ) :=
  scoreCDF p X (t + d) - scoreCDF p X (t - d)

theorem stepBand_nonneg (p : ProbDist A ℝ) (X : A → ℝ) (hd : 0 ≤ d) (t : ℝ) :
    0 ≤ stepBand p X d t :=
  sub_nonneg.mpr (scoreCDF_mono _ _ (by linarith))

theorem scoreShift_integrable (p : ProbDist A ℝ) (X : A → ℝ) (d a u : ℝ) :
    IntervalIntegrable (stepBand p X d) volume a u :=
  (show Monotone fun t => scoreCDF p X (t + d) from
    fun _ _ h => scoreCDF_mono p X (by linarith)).intervalIntegrable.sub
    (show Monotone fun t => scoreCDF p X (t - d) from
      fun _ _ h => scoreCDF_mono p X (by linarith)).intervalIntegrable

theorem stepBand_integral (p : ProbDist A ℝ) (X : A → ℝ) (hd : 0 ≤ d) (a u : ℝ) :
    (∫ t in a..u, stepBand p X d t) ≤ 2 * d := by
  have hi (r s) : IntervalIntegrable (scoreCDF p X) volume r s :=
    (scoreCDF_mono p X).intervalIntegrable
  have hr := intervalIntegral.integral_mono_on (show u - d ≤ u + d by linarith)
    (hi _ _) intervalIntegrable_const (fun t _ => (scoreCDF_mem p X t).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hr
  have hl := intervalIntegral.integral_nonneg (μ := volume) (show a - d ≤ a + d by linarith)
    (fun t _ => (scoreCDF_mem p X t).1)
  unfold stepBand
  rw [intervalIntegral.integral_sub (show Monotone fun t => scoreCDF p X (t + d) from
    fun _ _ h => scoreCDF_mono p X (by linarith)).intervalIntegrable
    (show Monotone fun t => scoreCDF p X (t - d) from
    fun _ _ h => scoreCDF_mono p X (by linarith)).intervalIntegrable,
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right]
  linarith only [hr, hl, intervalIntegral.integral_add_adjacent_intervals
    (hi (a - d) (a + d)) (hi _ (u + d)),
    intervalIntegral.integral_add_adjacent_intervals (hi (a - d) (u - d)) (hi _ (u + d))]

theorem reflect_integrable {f : ℝ → ℝ} (hi : ∀ a u, IntervalIntegrable f volume a u)
    (M : ℝ) : IntervalIntegrable (fun t => f (-t)) volume 0 M := by
  simpa only [neg_zero, neg_neg] using
    (IntervalIntegrable.iff_comp_neg (by simp)).mp (hi 0 (-M))

theorem paired_integral {f : ℝ → ℝ} (hi : ∀ a u, IntervalIntegrable f volume a u)
    (M : ℝ) :
    (∫ t in 0..M, f t + f (-t)) = ∫ t in -M..M, f t := by
  rw [intervalIntegral.integral_add (hi _ _) (reflect_integrable hi M),
    intervalIntegral.integral_comp_neg, neg_zero, add_comm,
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

end Rati.SLT.Switch
