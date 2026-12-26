/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockGap

/-!
# Stability of both private entropies at the limiting rate
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E X B : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) (s : E → B)

/-- The third coordinate also has a quantitative pinning inequality.
Use silence as the direction of time sharing. -/
theorem residual_slack {v : ℝ} (h : tension μ x s ≤ v) :
    singleRate μ x * (v - residualInfo μ x s) ≤ (v - singleRate μ x) * info μ x :=
  (tension_slack x μ.push_id (q := s) h).2

theorem private_gap (i : Bool) :
    μ.given (x i) s - μ.given (x i) (x (!i)) =
      residualInfo μ x s - help μ x s (!i) := by
  rw [residual_gained,help_gained,info,joint_reports]
  have h : μ.H (fun w => (x i w,x (!i) w)) = μ.H (reports x) := by
    cases i
    · rfl
    exact μ.H_congr (by simp [reports,and_comm])
  have j : μ.given (x i) (x (!i)) = μ.H (reports x) - μ.H (x (!i)) := by
    rw [given,h]
  rw [j]
  unfold gained
  cases i <;> simp only [Bool.not_true,Bool.not_false] <;>
    linarith only [μ.given_swap s (x true),μ.given_swap s (x false)]

/-- At excess v close to the optimal tension, each report's entropy
given the common auxiliary is close to its entropy given the other
report. The constants apply uniformly to all word lengths. -/
theorem private_stability {v : ℝ} (h : tension μ x s ≤ v) (i : Bool) :
    let delta := μ.given (x i) s - μ.given (x i) (x (!i))
    let r := singleRate μ x
    (-(v-r))*info μ x ≤ r*delta ∧ r*delta ≤ (v-r)*μ.given (x i) (x (!i)) := by
  have a := help_slack μ x s (!i) h
  rw [Bool.not_not] at a
  have b := residual_slack μ x s h
  rw [tension,max_le_iff,max_le_iff] at h
  have l : help μ x s (!i) ≤ v := by cases i; exacts [h.1.2,h.1.1]
  dsimp only
  rw [private_gap]
  constructor
  · linarith only [b,mul_le_mul_of_nonneg_left l (singleRate_nonneg μ x)]
  linarith only [a,mul_le_mul_of_nonneg_left h.2 (singleRate_nonneg μ x)]

end Rati.Condensation.TwoReader
