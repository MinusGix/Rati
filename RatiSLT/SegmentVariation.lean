/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointExposure

/-! # Local variation between two contamination rates

On the half of the segment nearest the pure population, the sum
of the two record densities dominates the pure reference. Squaring
the difference gains the square of the change in mixing weight.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule}
open Real BinaryEvidence TwoReports
variable {m : ℕ} {d L : ℝ}
variable {u v : unitInterval}

theorem contrast_weights {Y : Type*} [Fintype Y] {p : ProbDist Y ℝ} (hp : ∀ y, 0 < p y)
    (q : ProbDist Y ℝ) (h : u.val + v.val ≤ 1) :
    (ProbDist.mix u.val u.property.1 u.property.2 p q).triangular
      (ProbDist.mix v.val v.property.1 v.property.2 p q) ≤
      (u.val - v.val) ^ 2 * p.referenceDistance p q := by
  rw [ProbDist.triangular, ProbDist.referenceDistance, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  simp only [Rati.Math.Triangular.term, ProbDist.mix_apply]
  rw [show (1 - u.val) * p y + u.val * q y - ((1 - v.val) * p y + v.val * q y) =
    -(u.val - v.val) * (p y - q y) by ring, mul_pow, neg_sq, ← mul_div_assoc]
  refine div_le_div_of_nonneg_left (by positivity) (hp y) ?_
  linarith only [mul_le_mul_of_nonneg_right h (hp y).le,
    mul_nonneg (add_nonneg u.property.1 v.property.1) (q.nonneg y)]

theorem record_variation (hl : 0 ≤ L) (hi : info m d ≤ L ^ 2) (h : u.val + v.val ≤ 1) :
    recordContrast m d (path (point high) (point low) u) (path (point high) (point low) v) ≤
      (u.val - v.val) ^ 2 * ((4 * cosh L ^ 2 * exp (4 * cosh L ^ 2 * L ^ 2)) *
        info m d * 2 ^ 2) := by
  have he := endpoint_reference_distance hl hi (point low)
  rw [show meanGap (point low) = 2 by norm_num [meanGap, point_moment, low]] at he
  rw [recordContrast, records_path, records_path]
  exact (contrast_weights (fun y => record_positive _ y _) _ h).trans
    (mul_le_mul_of_nonneg_left he (sq_nonneg _))

theorem BoundedInfo.segment_tv (hi : BoundedInfo S) :
    ∃ A > (0 : ℝ), ∀ n (u v : unitInterval), u.val + v.val ≤ 1 →
      tvDist (S.pooled n (path (point high) (point low) u))
        (S.pooled n (path (point high) (point low) v)) ≤
        A * √(S.exposure n) * |u.val - v.val| := by
  obtain ⟨L, hL, hh⟩ := hi.per_record
  let B := 4 * cosh L ^ 2 * exp (4 * cosh L ^ 2 * L ^ 2) * 2 ^ 2
  have hB : 0 < B := by have := cosh_pos L; unfold B; positivity
  refine ⟨√B, by positivity, fun n u v huv => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt hB.le, sq_sqrt (S.exposure_nonneg n), sq_abs]
  refine ((le_mul_of_one_le_left (sq_nonneg _) one_le_two).trans
    (S.tv_contrast n _ _)).trans ?_
  rw [Schedule.contrast_range, Schedule.exposure, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (mul_le_mul_of_nonneg_left (record_variation (zero_le_one.trans hL) (hh i) huv)
    (Nat.cast_nonneg (S.N i))).trans_eq ?_
  unfold B
  ring

end Rati.SLT.DiscountProbe.FreshPanel
