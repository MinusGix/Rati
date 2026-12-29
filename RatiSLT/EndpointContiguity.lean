/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelSecondMoment
import RatiSLT.EndpointResolution
import RatiSLT.LocalContiguity

/-! # Uniform contiguity at a pure endpoint

Each person's record may be long. Bounded information per
person keeps the likelihood second moment bounded uniformly
over all populations a fixed number of resolutions away.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
open SampleConversion.Rare

theorem Schedule.pooled_positive (S : Schedule) (n : ℕ) (μ : Population) (y : S.Retained n) :
    0 < S.pooled n μ y := by
  rw [S.pooled_joint, Panels.joint, ProbDist.pi_apply]
  refine Finset.prod_pos fun i _ => ?_
  rw [ProbDist.iid_apply]
  exact Finset.prod_pos fun _ _ => record_positive _ _ _

theorem BoundedInfo.endpoint_secondMoment (hi : BoundedInfo S) :
    ∃ A > (0 : ℝ), ∀ n μ,
      secondMoment (S.pooled n μ) (S.pooled n (point high)) ≤
        exp (A * S.exposure n * meanGap μ ^ 2) := by
  obtain ⟨L, hL, hu⟩ := hi.per_record
  let A := 4 * cosh L ^ 2 * exp (4 * cosh L ^ 2 * L ^ 2)
  have hA : 0 < A := by have := cosh_pos L; unfold A; positivity
  refine ⟨A, hA, fun n μ => ?_⟩
  let b := fun i : Fin n => A * info (S.m i) (S.d i) * meanGap μ ^ 2
  rw [S.pooled_joint]
  refine (secondMoment_joint_le (S.people n) (S.person n) μ (point high) b
    (fun _ _ => record_positive _ _ _)
    (fun i => endpoint_reference_distance (zero_le_one.trans hL) (hu i) μ)).trans_eq ?_
  rw [Schedule.exposure, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold b Schedule.people
  ring

theorem BoundedInfo.endpoint_contiguous (hi : BoundedInfo S) (hs : Pooled S 1) :
    LocallyContiguous S.pooledFamily (point high) meanGap (fun n => √(S.exposure n)) := by
  refine locallyContiguous_of_secondMoment (fun n => S.pooled_positive n _) ?_
  obtain ⟨A, hA, hu⟩ := hi.endpoint_secondMoment
  intro a ha
  refine ⟨exp (A * a ^ 2), exp_pos _, ?_⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0)] with n hn μ hm
  refine (hu n μ).trans (exp_le_exp.mpr ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  have he := pow_le_pow_left₀ (mul_nonneg (meanGap_nonneg μ) (sqrt_nonneg _))
    ((le_div_iff₀ (sqrt_pos.mpr hn)).mp hm) 2
  rwa [mul_pow, sq_sqrt hn.le, mul_comm] at he

end Rati.SLT.DiscountProbe.FreshPanel
