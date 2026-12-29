/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordCorrection

/-! # When is total squared mismatch a sharp information clock?

The correction adds squared record exposures. The criterion
allows arbitrarily strong records within the given uniform
bound, provided they contribute a negligible share.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}

/-- Sum the squares after aggregating the signs from each person. -/
def Schedule.recordSquares (S : Schedule) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (S.N i : ℝ) * info (S.m i) (S.d i) ^ 2

theorem Schedule.recordSquares_nonneg (S : Schedule) (n : ℕ) : 0 ≤ S.recordSquares n :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem Schedule.fisher_gain (S : Schedule) (n : ℕ) :
    S.recordSquares n ≤ S.contaminationFisher n - 4 * S.exposure n := by
  rw [recordSquares, fisher_sum, exposure, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm 4, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (recordFisher_correction (le_refl _)).1 (Nat.cast_nonneg _)

theorem Schedule.fisher_correction (hi : ∀ i, info (S.m i) (S.d i) ≤ L) (n : ℕ) :
    S.contaminationFisher n - 4 * S.exposure n ≤
      16 * exp (4 * L) * S.recordSquares n := by
  rw [fisher_sum, exposure, recordSquares, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm 4, ← mul_sub, mul_left_comm (16 * _)]
  exact mul_le_mul_of_nonneg_left (recordFisher_correction (hi i)).2 (Nat.cast_nonneg _)

theorem BoundedInfo.fisher_correction (hi : BoundedInfo S) :
    (fun n => S.contaminationFisher n - 4 * S.exposure n) =Θ[atTop] S.recordSquares := by
  obtain ⟨L, hL⟩ := hi
  have hp (n) := (S.recordSquares_nonneg n).trans (S.fisher_gain n)
  constructor
  · refine IsBigO.of_bound (16 * exp (4 * L)) (Eventually.of_forall fun n => ?_)
    rw [Real.norm_of_nonneg (hp n), Real.norm_of_nonneg (S.recordSquares_nonneg n)]
    exact Schedule.fisher_correction hL n
  refine IsBigO.of_bound' (Eventually.of_forall fun n => ?_)
  rw [Real.norm_of_nonneg (hp n), Real.norm_of_nonneg (S.recordSquares_nonneg n)]
  exact S.fisher_gain n

theorem BoundedInfo.fisher_equivalent_iff (hi : BoundedInfo S) :
    S.contaminationFisher ~[atTop] (fun n => 4 * S.exposure n) ↔
      S.recordSquares =o[atTop] S.exposure := by
  exact hi.fisher_correction.isLittleO_congr_left.trans
    (isLittleO_const_mul_right_iff (by norm_num : (4 : ℝ) ≠ 0))

theorem boundedInfo_of_limit {r : ℝ}
    (h : Tendsto (fun i => info (S.m i) (S.d i)) atTop (𝓝 r)) : BoundedInfo S := by
  obtain ⟨a, ha⟩ := h.bddAbove_range
  exact ⟨a, fun i => ha ⟨i, rfl⟩⟩

theorem Pooled.weak_fisher (hs : Pooled S 1)
    (h : Tendsto (fun i => info (S.m i) (S.d i)) atTop (𝓝 0)) :
    S.contaminationFisher ~[atTop] (fun n => 4 * S.exposure n) := by
  apply ((boundedInfo_of_limit h).fisher_equivalent_iff).mpr
  have hh : (fun i => (S.N i : ℝ) * info (S.m i) (S.d i) ^ 2) =o[atTop]
      (fun i => (S.N i : ℝ) * info (S.m i) (S.d i)) := by
    refine isLittleO_iff.mpr fun ε he => ?_
    filter_upwards [h.eventually (gt_mem_nhds he)] with i hi
    have ha : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      sq, ← mul_assoc, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (le_of_lt hi) (by positivity)
  exact hh.sum_range (fun i => by change 0 ≤ (S.N i : ℝ) * _; unfold info; positivity) hs.exposure

end Rati.SLT.DiscountProbe.FreshPanel
