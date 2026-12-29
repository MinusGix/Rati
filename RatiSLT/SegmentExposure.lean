/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SegmentVariation
import RatiSLT.RecordSuppression
import Rati.Learning.TriangularEvidence

/-! # Separation of pure populations controls exposure

A rescaled sign witnesses discrimination for one response.
For an individual's entire record the product lower bound
retains a fixed fraction when information per person is bounded.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule}
open Real BinaryEvidence TwoReports
variable {m : ℕ} {d L : ℝ}

theorem sign_separation (hd : |d| ≤ L) :
    2 * ((cosh L ^ 2)⁻¹) ^ 2 * d ^ 2 ≤ (choice d).triangular (choice (-d)) := by
  let c := (cosh L ^ 2)⁻¹
  have h := endpoint_drift hd low
  rw [show low.val = -1 from rfl, mul_neg_one] at h
  have hs (z : ℝ) : (choice z).expect (fun i => sign i ^ 2) = 1 := by
    rw [show (fun i => sign i ^ 2) = (fun _ => (1 : ℝ)) by
      funext i; cases i <;> norm_num [sign]]
    exact ProbDist.expect_const _ _
  have hh := (choice d).triangular_score (choice (-d)) sign (c * d)
  rw [expect_sign, expect_sign, hs, hs] at hh
  unfold c at hh
  linarith only [hh, mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (cosh L ^ 2)⁻¹)]

theorem record_separation (hL : 0 ≤ L) (hi : info m d ≤ L ^ 2) :
    let c := ((cosh L ^ 2)⁻¹) ^ 2
    2 * c / (1 + c * L ^ 2) * info m d ≤
      recordContrast m d (point high) (point low) := by
  intro c
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [info, recordContrast_empty]
  have hd : |d| ≤ L := by
    apply le_of_sq_le_sq _ hL
    rw [sq_abs]
    exact (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm : 1 ≤ (m : ℝ))).trans hi
  have hc : 0 ≤ c := sq_nonneg _
  have hh : 2 * c * info m d ≤ m * (choice d).triangular (choice (-d)) := by
    rw [info, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (sign_separation hd) (Nat.cast_nonneg _)
  rw [recordContrast, records_point, records_point, show high.val = 1 from rfl,
    show low.val = -1 from rfl, mul_one, mul_neg_one]
  refine le_trans ?_ (ProbDist.triangular_iid_lower _ _ _)
  have h₀ := ProbDist.triangular_nonneg (choice d) (choice (-d))
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh, mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ c * ((m : ℝ) * (choice d).triangular (choice (-d))))]

theorem BoundedInfo.segment_separation (hi : BoundedInfo S) :
    ∃ a > (0 : ℝ), ∀ n, a * S.exposure n ≤ S.contrast n (point high) (point low) := by
  obtain ⟨L, hL, hh⟩ := hi.per_record
  let c := ((cosh L ^ 2)⁻¹) ^ 2
  have hc : 0 < c := by have := cosh_pos L; unfold c; positivity
  refine ⟨2 * c / (1 + c * L ^ 2), by positivity, fun n => ?_⟩
  rw [Schedule.exposure, Schedule.contrast_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (record_separation (zero_le_one.trans hL) (hh i))
    (Nat.cast_nonneg _)

end Rati.SLT.DiscountProbe.FreshPanel
