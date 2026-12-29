/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CoupledLikelihood
import RatiSLT.AverageAction

/-! # The exact cost of a displaced threshold

The reference action switches when the coordinate plus the
noise becomes positive. The oracle switches at -b. On a bounded
interval their integrated regret is half the squared distance
between their switches, with both switches clipped to the interval.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {p : ProbDist A ℝ} {X : A → ℝ}
    {M b x t u a d K : ℝ}

def scoreStep (x t : ℝ) : ℝ := if 0 < x + t then 1 else 0

def stepCut (M x : ℝ) := min M (max (-M) (-x))

def hingeLoss (b t q : ℝ) := max (t + b) 0 - (t + b) * q

theorem scoreStep_mem (x t : ℝ) : scoreStep x t ∈ Icc (0 : ℝ) 1 := by
  unfold scoreStep
  split <;> constructor <;> norm_num

theorem scoreStep_mono (x : ℝ) : Monotone (scoreStep x) := by
  intro a b hab
  unfold scoreStep
  split_ifs <;> linarith

theorem stepCut_eq (hx : |x| ≤ M) : stepCut M x = -x := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hx
  rw [stepCut, max_eq_right (neg_le_neg h₂), min_eq_right (by linarith)]

theorem step_integral (hm : 0 ≤ M) (x b : ℝ) :
    (∫ t in -M..M, (t + b) * scoreStep x t) =
      (M + b) ^ 2 / 2 - (stepCut M x + b) ^ 2 / 2 := by
  have he : (fun t => (t + b) * scoreStep x t) = (Ioi (-x)).indicator (fun t => t + b) := by
    funext t
    simp only [indicator, mem_Ioi, scoreStep]
    split_ifs <;> simp only [mul_one, mul_zero] <;> linarith
  rw [he, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioi,
    Ioc_inter_Ioi, stepCut]
  rcases le_total (max (-M) (-x)) M with ha|ha
  · rw [min_eq_right ha, ← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_add (show IntervalIntegrable (fun t : ℝ => t) volume _ _
        from continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [min_eq_left ha, Ioc_eq_empty ha.not_gt, setIntegral_empty, sub_self]

theorem hinge_integrable {q : ℝ → ℝ} (hq : Monotone q) (b a u : ℝ) :
    IntervalIntegrable (fun t => hingeLoss b t (q t)) volume a u :=
  ((show Continuous fun t : ℝ => max (t + b) 0 by fun_prop).intervalIntegrable a u).sub
    (hq.intervalIntegrable.continuousOn_mul (by fun_prop))

theorem hinge_integral (hb : |b| ≤ M) (x : ℝ) :
    (∫ t in -M..M, hingeLoss b t (scoreStep x t)) = (stepCut M x + b) ^ 2 / 2 := by
  have he : (fun t => max (t + b) 0) = fun t => (t + b) * scoreStep b t := by
    funext t
    unfold scoreStep
    split
    · rw [mul_one, max_eq_left (by linarith)]
    rw [mul_zero, max_eq_right (by linarith)]
  have hm := (abs_nonneg _).trans hb
  unfold hingeLoss
  rw [intervalIntegral.integral_sub ((show Continuous fun t : ℝ => max (t + b) 0 by
    fun_prop).intervalIntegrable _ _) ((scoreStep_mono x).intervalIntegrable.continuousOn_mul
      (by fun_prop)), he, step_integral hm, step_integral hm, stepCut_eq hb]
  ring

end Rati.SLT.Switch
