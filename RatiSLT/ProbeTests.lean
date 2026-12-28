/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbePowers
import RatiSLT.SpikeSample
import Rati.Learning.OrderedTests

/-! # Testing all candidate signals and verifying the cutoff assumptions -/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {ι Ω W : Type*} [Fintype ι] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {d : ι → ℝ} {X : ι → Ω → Bool}
  {f : W → ℝ} {S : Set W} {s v δ : ℝ}

omit [IsProbabilityMeasure P] in
theorem IsProbeSample.ratio_experiment [MeasurableSpace W]
    (hx : IsProbeSample P d 0 X) (hd : ∀ i, |d i| ≤ 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    Spike.Experiment P S (fun w => f w ^ 2 / 2)
      (2 + strength d) curvature 4 (curvature / 2) (Real.exp (4 * curvature ^ 2) * Real.sqrt 2)
      (fun ω => probeRatio d 0 f (fun i => X i ω))
      (fun ω => spikeBudget d 0 (fun i => X i ω)) := by
  classical
  have he := spike_experiment hd (u := 0) (by simp) hf hb
  exact (he.change_loss (K' := fun w => f w ^ 2 / 2) (c' := curvature) (C' := 4)
    (fun _ _ => by ring) (fun _ _ => by ring)).comp hx.joint_law

theorem IsProbeSample.max_ratio (hx : IsProbeSample P d 0 X) (f : W → ℝ) (S : Set W)
    {R : ℝ} (hR : 0 < R) :
    P.real {ω | ∃ w ∈ S, R < probeRatio d 0 f (fun i => X i ω) w} ≤ 2 / R := by
  classical
  apply two_sided_test (L := probeRatio d 0 f) (Y := fun ω i => X i ω) hR (score d 0)
  · exact fun _ _ _ => (div_pos (likelihood_pos _ _ _) (likelihood_pos _ _ _)).le
  · intro w _
    refine ⟨hx.joint_law.integrable_comp_of_integrable
      (g := fun x => probeRatio d 0 f x w) Integrable.of_finite, ?_⟩
    rw [hx.integral_joint (fun x => probeRatio d 0 f x w), ProbDist.expect,
      ← (probeChannel d (f w)).sum_eq_one]
    exact le_of_eq (Finset.sum_congr rfl fun x _ => mul_div_cancel₀ _ (likelihood_pos d x 0).ne')
  · intro w _
    rcases le_total 0 (f w) with hw | hw
    · left
      intro x y h
      simp only [probeRatio, likelihood_ratio, sub_zero, Real.exp_le_exp, sub_le_sub_iff_right]
      exact mul_le_mul_of_nonneg_right h hw
    · right
      intro x y h
      simp only [probeRatio, likelihood_ratio, sub_zero, Real.exp_le_exp, sub_le_sub_iff_right]
      exact mul_le_mul_of_nonpos_right h hw

end Rati.SLT.DiscountProbe
