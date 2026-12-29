/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RuleLearning
import Rati.Learning.AlmostEstimation
import Rati.Learning.FrequentEvents

/-! # Pooling countably many reliable screens

A single deterministic rule can be reliable at a distinguished
state while eventually taking the costly action only on records
given high acceptance probability by each fixed member of a list.
The number of rules enforced at once grows sufficiently slowly.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped Topology

variable {W : Type*} [MeasurableSpace W] {x : W}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    (q : ℕ → ∀ n, Y n → ProbDist Bool ℝ)

def passes (k n : ℕ) (y : Y n) : Prop :=
  ∀ j < k, 1 - q j n y true < 1 / 2

theorem passes_limit
    (h : ∀ j, Tendsto (fun n => (P n).uptake (q j n) x) atTop (𝓝 1)) (k : ℕ) :
    Tendsto (fun n => ((P n).law x).chance (passes q k n)) atTop (𝓝 1) := by
  induction k with
  | zero =>
    simp [passes, ProbDist.chance, ProbDist.expect_const]
  | succ k ih =>
    have ht : Tendsto (fun n => ((P n).law x).expect (fun y => 1 - q k n y true))
        atTop (𝓝 0) := by
      simpa only [uptake, ProbDist.expect_sub, ProbDist.expect_const, sub_self] using
        (h k).const_sub 1
    refine ProbDist.chance_one_of_imp (ProbDist.chance_small_and ih
      (fun n y => sub_nonneg.mpr ((q k n y).le_one true)) ht (half_pos one_pos)) ?_
    intro n y _ hy j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hk|rfl
    · exact hy.2 j hk
    exact hy.1

/-- Each fixed screen eventually bounds the acceptance probability pointwise. -/
theorem countable_screen
    (h : ∀ j, Tendsto (fun n => (P n).uptake (q j n) x) atTop (𝓝 1)) :
    ∃ d : ∀ n, Y n → Bool,
      Tendsto (fun n => (P n).uptake (fun y => ProbDist.dirac (d n y)) x) atTop (𝓝 1) ∧
      ∀ j, ∀ᶠ n in atTop, ∀ y, ProbDist.dirac (d n y) true ≤ 2 * q j n y true := by
  classical
  let G (n k : ℕ) := |((P n).law x).chance (passes q k n) - 1| ≤ 1 / ((k : ℝ) + 1)
  have he (k) : ∀ᶠ n in atTop, G n k := by
    filter_upwards [(Metric.tendsto_nhds.mp (passes_limit q h k)) _ (by positivity :
      0 < 1 / ((k : ℝ) + 1))] with n hn
    exact (Real.dist_eq _ _).symm.trans_le hn.le
  obtain ⟨u, hu, hg⟩ := slow_selection he
  let d (n) (y : Y n) : Bool := decide (passes q (u n) n y)
  refine ⟨d, ?_, fun j => ?_⟩
  · have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hu
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [hg] with n hn
    have hh : (P n).uptake (fun y => ProbDist.dirac (d n y)) x =
        ((P n).law x).chance (passes q (u n) n) := by
      simp [uptake, ProbDist.chance, d, ProbDist.dirac_apply]
    rw [hh, Real.dist_eq]
    exact hn
  filter_upwards [hu.eventually (eventually_gt_atTop j)] with n hn y
  by_cases hy : passes q (u n) n y
  · simp [d, hy, ProbDist.dirac_apply]
    linarith only [hy j hn]
  simpa [d, hy, ProbDist.dirac_apply] using (q j n y).nonneg true

end Rati.SLT.LawFamily
