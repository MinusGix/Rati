/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramRadius

/-!
# Each varying count costs at most half a logarithm up to a constant

The estimate uses the variance of a sum of independent indicators
and holds uniformly in the source probabilities.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E : Type} [Fintype E] (μ : Law E) {n : ℕ}

/-- Radius about the integer part of the mean. -/
theorem centered (k : E → Fin (n + 1)) :
    let g := fun w => ((k w).val : ℝ)
    μ.p.expect (fun w => (g w - μ.p.expect g)^2) ≤ n →
    μ.H k ≤ log (n+1:ℝ) / 2 + (1 + log 4) := by
  intro g v
  let m := ⌊μ.p.expect g⌋₊
  have a : 0 ≤ μ.p.expect g :=
    Finset.sum_nonneg fun i _ => mul_nonneg (μ.p.nonneg _) (Nat.cast_nonneg _)
  have b : (μ.p.expect g - m)^2 ≤ 1 := by
    have c : 0 ≤ μ.p.expect g - m := sub_nonneg.mpr (Nat.floor_le a)
    have d : μ.p.expect g - m ≤ 1 := by
      unfold m
      linarith only [Nat.lt_floor_add_one (μ.p.expect g)]
    nlinarith only [c,d]
  have r : μ.p.expect (fun w => (g w - m)^2) ≤ n+1 := by
    rw [centered_second] at v ⊢
    linarith only [v,b]
  have p := (μ.p.expect_abs_le_sqrt (fun w => g w - m)).trans (sqrt_le_sqrt r)
  refine (radius μ k m (by positivity) p).trans ?_
  have b : 1 ≤ √(n+1:ℝ) := Real.one_le_sqrt.mpr (by simp)
  have t : log (2*(√(n+1:ℝ) + 1)) ≤ log (4 * √(n+1:ℝ)) :=
    log_le_log (by positivity) (by linarith only [b])
  rw [log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity),log_sqrt (by positivity)] at t
  linarith only [t]

theorem one_count (a : E) (n : ℕ) :
    (μ.iid n).H (fun w => counts n w a) ≤ log (n+1:ℝ) / 2 + (1 + log 4) := by
  classical
  let f := fun b => if b = a then (1:ℝ) else 0
  have u : μ.p.expect (fun b => f b ^ 2) ≤ 1 := by
    simp [f,expect,mul_ite,μ.p.le_one]
  have h : (fun w : Sample E n => ((counts n w a).val : ℝ)) =
      fun w => ∑ i, f (w i) := by
    funext w
    rw [← counts_sum n w f]
    simp [f,mul_ite]
  apply centered
  dsimp only
  simp_rw [show ∀ w : Sample E n, ((counts n w a).val : ℝ) = ∑ i, f (w i) from congrFun h]
  exact (variance_iid_sum μ.p f n).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) u)

end Rati.Condensation.TwoReader.Histogram
