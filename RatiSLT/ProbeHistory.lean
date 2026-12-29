/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbePath
import RatiSLT.Cumulative

/-! # Cumulative experiments on the realized adaptive design

A path determines a single infinite sequence of probe strengths.
One-based indexing agrees with the cumulative-design API. The
sequence itself can depend on every previous action.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}

/-- The zeroth entry is unused by the cumulative design. -/
def realized (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : ℕ → ℝ
  | 0 => 0
  | n + 1 => H.pick n (history X n ω)

theorem designs_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :
    H.designs X ω = cumulative (H.realized X ω) := rfl

theorem scorePath_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (u : ℝ) (n : ℕ) :
    H.scorePath u X n ω = score (cumulative (H.realized X ω) n) u (records X ω n) := rfl

theorem timePath_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.timePath X n ω = 2 + strength (cumulative (H.realized X ω) n) := rfl

theorem growing_iff (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :
    H.Growing X ω ↔ ¬ Summable (fun i => H.realized X ω i ^ 2) := by
  rw [← cumulative_diverges_iff, Growing]
  simp only [timePath_eq]
  refine ⟨fun hh => ?_, tendsto_atTop_add_const_left _ 2⟩
  simpa only [neg_add_cancel_left] using tendsto_atTop_add_const_left _ (-2) hh

theorem finite_iff (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :
    ¬H.Growing X ω ↔ Summable (fun i => H.realized X ω i ^ 2) := by
  rw [growing_iff, not_not]

theorem divergence_limit (hs : Summable (fun i => d i ^ 2)) (u v : ℝ) :
    Tendsto (fun n => divergence (cumulative d n) u v) atTop
      (𝓝 (totalDivergence d u v)) := by
  let f (i : ℕ) := klDiv (choice (d (i + 1) * u)) (choice (d (i + 1) * v))
  have hi := (summable_nat_add_iff 1).mpr hs
  have hf : Summable f := by
    apply ((hi.mul_right ((v - u) ^ 2)).div_const 2).of_nonneg_of_le
    · exact fun i => klDiv_nonneg fun _ _ => (choice_pos _ _).ne'
    intro i
    simpa only [divergence, strength, Finset.univ_unique, Finset.sum_singleton, f] using
      divergence_upper (fun _ : Unit => d (i + 1)) u v
  exact hf.tendsto_sum_tsum_nat.congr fun n => (Fin.sum_univ_eq_sum_range f n).symm

end Rati.SLT.DiscountProbe.ProbePlan
