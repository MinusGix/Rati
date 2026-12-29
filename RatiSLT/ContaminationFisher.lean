/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordFisher
import RatiSLT.PanelCubic

/-! # Information at the pure population

For a retained panel the information in the contamination
direction adds across people. It can be computed from the
schedule before observing a single action.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}

/-- Fisher information at zero for the fraction of low-signal people. -/
def Schedule.contaminationFisher (S : Schedule) (n : ℕ) :=
  panelInfo (S.people n) (S.person n) (point high) (point low)

theorem Schedule.fisher_sum (S : Schedule) (n : ℕ) :
    S.contaminationFisher n =
      ∑ i ∈ Finset.range n, (S.N i : ℝ) * recordFisher (S.m i) (S.d i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem Schedule.fisher_eq (S : Schedule) (n : ℕ) :
    S.contaminationFisher n =
      ∑ i ∈ Finset.range n, (S.N i : ℝ) * ((1 + 4 * sinh (S.d i) ^ 2) ^ S.m i - 1) := by
  simp only [fisher_sum, recordFisher_eq]

theorem Schedule.fisher_lower (S : Schedule) (n : ℕ) :
    4 * S.exposure n ≤ S.contaminationFisher n := by
  rw [fisher_sum, exposure, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (recordFisher_lower _ _) (Nat.cast_nonneg _)

theorem Schedule.fisher_nonneg (S : Schedule) (n : ℕ) : 0 ≤ S.contaminationFisher n :=
  (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (S.exposure_nonneg n)).trans (S.fisher_lower n)

theorem Schedule.fisher_upper (hi : ∀ i, info (S.m i) (S.d i) ≤ L) (n : ℕ) :
    S.contaminationFisher n ≤ 4 * exp (4 * L) * S.exposure n := by
  rw [fisher_sum, exposure, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (4 * _)]
  exact mul_le_mul_of_nonneg_left (recordFisher_bounds (hi i)).2 (Nat.cast_nonneg _)

theorem Schedule.excess_upper (hi : ∀ i, info (S.m i) (S.d i) ≤ L) (n : ℕ) :
    panelExcess (S.people n) (S.person n) (point high) (point low) ≤
      25 / 2 * exp (25 / 2 * L) * S.exposure n := by
  rw [panelExcess, exposure, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (25 / 2 * _)]
  exact mul_le_mul_of_nonneg_left (record_third_excess (hi i)) (Nat.cast_nonneg _)

theorem Pooled.fisher (hs : Pooled S 1) : Tendsto S.contaminationFisher atTop atTop :=
  tendsto_atTop_mono S.fisher_lower (hs.exposure.const_mul_atTop (by norm_num : (0 : ℝ) < 4))

end Rati.SLT.DiscountProbe.FreshPanel
