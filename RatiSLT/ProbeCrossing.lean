/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbePlan
import Rati.Learning.TimeUniform

/-! # The score on an adaptive information clock

Tilt the entire experiment by a constant shift of the signal.
The normalizing term is the divergence of the realized design,
which is at most half the information times the squared shift.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {u v c : ℝ} {n : ℕ}

def timePath (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  H.clock n (history X n ω)

def scorePath (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  H.residual u n (history X n ω)

theorem time_ge (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    2 ≤ H.timePath X n ω := H.clock_ge _

theorem time_succ (H : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    H.timePath X (n+1) ω = H.timePath X n ω + H.pick n (history X n ω) ^ 2 := by
  rw [timePath, history_succ, clock_follow]; rfl

theorem time_mono (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :
    Monotone (fun n => H.timePath X n ω) :=
  monotone_nat_of_le_succ fun n => by rw [time_succ]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem score_succ (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    H.scorePath u X (n+1) ω =
      H.scorePath u X n ω + scoreTerm (H.pick n (history X n ω)) u (X n ω) := by
  rw [scorePath, history_succ, residual_follow]; rfl

theorem reweight (H : ProbePlan) (u v : ℝ) (a : Row n) :
    H.law v n a = H.law u n a *
      Real.exp (H.residual u n a * (v - u) - divergence (H.probes a) u v) :=
  (H.experiment n).reweight u v a

theorem reweight_lower (H : ProbePlan) (u v : ℝ) (a : Row n) :
    H.law u n a * Real.exp (H.residual u n a * (v - u) - H.info n a * (v - u) ^ 2 / 2) ≤
      H.law v n a := by
  rw [reweight H u v]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_sub_left (divergence_upper (H.probes a) u v) _)) (H.law_pos u a).le

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.line_bound (hx : Follows P H u X) :
    HasLineBound P (H.scorePath u X) (H.timePath X) := by
  intro θ b
  let E : Events := fun n a => b ≤ θ * H.residual u n a - H.clock n a * θ ^ 2 / 2
  have he (m : ℕ) (a : Row m) (ha : E m a) :
      H.law u m a * Real.exp b ≤ H.law (u + θ) m a := by
    refine le_trans ?_ (H.reweight_lower u (u + θ) a)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (H.law_pos u a).le
    rw [add_sub_cancel_left, mul_comm (H.residual _ _ _)]
    exact le_trans ha (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) (sq_nonneg θ)) zero_le_two) _)
  have h := crossing_ratio (D := H.law u) (E := E) hx (H.coherent u)
    (H.coherent (u + θ)).superWeight (Real.exp_pos b) he
  rw [ProbDist.sum_eq_one, one_div, ← Real.exp_neg] at h
  exact h

theorem Follows.ae_lil_upper (hx : Follows P H u X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => H.timePath X n ω) atTop atTop → ∀ c : ℝ, 2 < c →
      ∀ᶠ n in atTop, H.scorePath u X n ω ^ 2 ≤
        c * H.timePath X n ω * Real.log (Real.log (H.timePath X n ω)) :=
  hx.line_bound.ae_lil_upper (H.time_ge X)

end Rati.SLT.DiscountProbe.ProbePlan
