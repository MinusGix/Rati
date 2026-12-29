/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignAllocation

/-! # One independent individual for every sign

Splitting records preserves both the mismatch and sign count
at every horizon. With vanishing mismatch it drives every
record into the weak regime.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}
variable {V : Schedule} {i j : ℕ} {x a b : ℝ}

def Schedule.separate (S : Schedule) := oneSign (fun i => S.N i * S.m i) S.d

theorem Schedule.separate_signs (S : Schedule) (i : ℕ) :
    S.separate.N i * S.separate.m i = S.N i * S.m i ∧ S.separate.d i = S.d i :=
  ⟨Nat.mul_one _, rfl⟩

theorem Schedule.separate_longer (hm : ∀ i, 0 < S.m i) : LongerRecords S.separate S :=
  ⟨fun i => (S.separate_signs i).1, rfl, hm⟩

theorem Schedule.separate_exposure (S : Schedule) : S.separate.exposure = S.exposure := by
  rw [← S.separate.actionBudget_eq_exposure, ← S.actionBudget_eq_exposure,
    separate, actionBudget_one]
  rfl

theorem Schedule.separate_pooled (S : Schedule) : Pooled S.separate 1 ↔ Pooled S 1 := by
  rw [pooled_one_iff_exposure, S.separate_exposure, pooled_one_iff_exposure]

theorem Schedule.separate_weak (hd : Tendsto S.d atTop (𝓝 0)) :
    Tendsto (fun i => info (S.separate.m i) (S.separate.d i)) atTop (𝓝 0) := by
  simpa [separate, oneSign, info] using hd.pow 2

theorem Pooled.separate_fisher (hs : Pooled S 1) (hd : Tendsto S.d atTop (𝓝 0)) :
    S.separate.contaminationFisher ~[atTop] (fun n => 4 * S.exposure n) := by
  have hh := ((S.separate_pooled).mpr hs).weak_fisher (Schedule.separate_weak hd)
  rwa [S.separate_exposure] at hh

theorem strongEfficiency_gt {r : ℝ} (hr : 0 < r) : 4 < strongEfficiency r := by
  rw [strongEfficiency, lt_div_iff₀ hr]
  linarith only [add_one_lt_exp (by positivity : (4 : ℝ) * r ≠ 0)]

end Rati.SLT.DiscountProbe.FreshPanel
