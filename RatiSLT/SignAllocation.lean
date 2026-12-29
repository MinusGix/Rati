/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordAllocation

/-! # Regrouping a fixed supply of signs into longer records

Two schedules can have identical action budgets and the
same first-order learnability while differing in the
information relevant to a growing prediction price.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}
variable {V : Schedule} {i j : ℕ} {x a b : ℝ}

theorem Schedule.actionBudget_eq_exposure (S : Schedule) : S.actionBudget = S.exposure := by
  funext n
  rw [actionBudget, signBudget, exposure, ← Fin.sum_univ_eq_sum_range]
  simp only [info, Nat.cast_mul, mul_assoc]

theorem pooled_one_iff_exposure (S : Schedule) :
    Pooled S 1 ↔ Tendsto S.exposure atTop atTop := by
  refine ⟨Pooled.exposure, fun h => ?_⟩
  rw [pooled_iff_uncapped]
  let f i := (S.N i : ℝ) * info (S.m i) (S.d i)
  have he (i : ℕ) : (if width 1 ≤ S.m i then (S.N i : ℝ) * info (S.m i) (S.d i) ^ 1
      else 0) = f i := by
    rw [width_odd (by decide), pow_one]
    split
    · rfl
    rename_i hm
    simp [f, info, show S.m i = 0 by omega]
  simp only [he]
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := f) (fun _ => by unfold f info; positivity)).mpr h

/-- S and V use the same actions, with weakly longer records under V. -/
structure LongerRecords (S V : Schedule) : Prop where
  signs : ∀ i, S.N i * S.m i = V.N i * V.m i
  mismatch : S.d = V.d
  length : ∀ i, S.m i ≤ V.m i

theorem LongerRecords.exposure (h : LongerRecords S V) : S.exposure = V.exposure := by
  rw [← S.actionBudget_eq_exposure, ← V.actionBudget_eq_exposure, Schedule.actionBudget,
    Schedule.actionBudget, funext h.signs, h.mismatch]

theorem LongerRecords.pooled (h : LongerRecords S V) : Pooled S 1 ↔ Pooled V 1 := by
  rw [pooled_one_iff_exposure, h.exposure, pooled_one_iff_exposure]

theorem LongerRecords.bounded (h : LongerRecords S V) (hi : BoundedInfo V) : BoundedInfo S := by
  obtain ⟨L, hl⟩ := hi
  refine ⟨L, fun i => le_trans ?_ (hl i)⟩
  rw [h.mismatch]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.length i) (sq_nonneg _)

theorem LongerRecords.fisher (h : LongerRecords S V) (n : ℕ) :
    S.contaminationFisher n ≤ V.contaminationFisher n := by
  rw [S.fisher_sum, V.fisher_sum, h.mismatch]
  exact Finset.sum_le_sum fun i _ => recordFisher_allocate (h.length i) (h.signs i) _

end Rati.SLT.DiscountProbe.FreshPanel
