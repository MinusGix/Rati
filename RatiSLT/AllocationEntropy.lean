/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignAllocation
import RatiSLT.StationaryMixtures

/-! # Testing a population against a pure type at fixed sign count

The pure reference can be any signal, and the alternative
can have arbitrary mixing law. The comparison needs no
bound on information per person.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}
variable {V : Schedule} {i j : ℕ} {x a b : ℝ}

theorem stationary_records (d : ℝ) (μ : Population) :
    RecordKL.Stationary (fun n => (records n d).population μ) :=
  stationary_average (F := fun n => records n d) (μ : Measure Signal)
    (fun x => RecordKL.stationary_iid (choice (d * x.val)))

theorem record_kl_allocate (h : i ≤ j) (he : m * i = k * j) (d : ℝ)
    (μ : Population) (x : Signal) :
    (m : ℝ) * klDiv ((records i d).population μ) ((records i d).population (point x)) ≤
      (k : ℝ) * klDiv ((records j d).population μ) ((records j d).population (point x)) := by
  rw [records_point, records_point]
  exact (stationary_records d μ).allocate (choice_pos (d * x.val)) h he

theorem Schedule.pooled_kl (S : Schedule) (n : ℕ) (μ ν : Population) :
    klDiv (S.pooled n μ) (S.pooled n ν) =
      ∑ i : Fin n, (S.N i : ℝ) * klDiv (S.person n i μ) (S.person n i ν) :=
  joint_kl (S.people n) (p := S.person n) (x := ν) (z := μ)
    (fun _ _ => record_positive _ _ _) (fun _ _ => record_positive _ _ _)

theorem LongerRecords.kl (h : LongerRecords S V) (n : ℕ) (μ : Population) (x : Signal) :
    klDiv (S.pooled n μ) (S.pooled n (point x)) ≤
      klDiv (V.pooled n μ) (V.pooled n (point x)) := by
  rw [S.pooled_kl, V.pooled_kl]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold Schedule.person
  rw [h.mismatch]
  exact record_kl_allocate (h.length i) (h.signs i) _ μ x

end Rati.SLT.DiscountProbe.FreshPanel
