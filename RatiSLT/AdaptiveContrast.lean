/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCrossing
import RatiSLT.ProbeInformation

/-! # Predictable contrasts of a centered binary score

The demonstrator's probe plan and the weights in the contrast
may be unrelated. Both can use the entire observed prefix.
Tilting the conditional log odds gives a time-uniform bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Real
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H G : ProbePlan}
  {u v c b θ : ℝ} {n i k : ℕ} {ω : Ω}

def tiltPlan (H : ProbePlan) (u : ℝ) (G : ProbePlan) (θ : ℝ) : ProbePlan where
  pick i a := H.pick i a * u + θ * G.pick i a

def contrast (H : ProbePlan) (u : ℝ) (G : ProbePlan) (n : ℕ) (a : Row n) :=
  ∑ i, G.probes a i * (sign (a i) - tanh (H.probes a i * u))

def contrastPath (H : ProbePlan) (u : ℝ) (G : ProbePlan) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  H.contrast u G n (history X n ω)

theorem contrast_eq (H : ProbePlan) (u : ℝ) (G : ProbePlan) (X : ℕ → Ω → Bool)
    (n : ℕ) (ω : Ω) :
    H.contrastPath u G X n ω = ∑ i ∈ Finset.range n,
      G.pick i (history X i ω) * (sign (X i ω) - tanh (H.pick i (history X i ω) * u)) :=
  Fin.sum_univ_eq_sum_range (fun i => G.pick i (history X i ω) *
    (sign (X i ω) - tanh (H.pick i (history X i ω) * u))) n

theorem choice_shift (u v : ℝ) (a : Bool) :
    choice u a * exp (v * (sign a - tanh u) - v ^ 2 / 2) ≤ choice (u + v) a := by
  rw [mul_comm, ← le_div_iff₀ (choice_pos u a), ← le_log_iff_exp_le
    (div_pos (choice_pos _ _) (choice_pos _ _)), log_ratio_sub]
  obtain ⟨z, _, he⟩ := kl_choice_taylor u (u + v)
  rw [kl_choice_eq, add_sub_cancel_left] at he
  have hl := mul_le_of_le_one_left (sq_nonneg v)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_cosh z) (n := 2)))
  linarith only [he, hl]

theorem tilt_lower (H : ProbePlan) (u : ℝ) (G : ProbePlan) (θ : ℝ) (a : Row n) :
    H.law u n a * exp (θ * H.contrast u G n a - G.info n a * θ ^ 2 / 2) ≤
      (H.tiltPlan u G θ).law 1 n a := by
  rw [contrast, info, strength, Finset.mul_sum, Finset.sum_mul, Finset.sum_div,
    ← Finset.sum_sub_distrib, exp_sum, law_apply, law_apply, likelihood, likelihood,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (choice_pos _ _).le (exp_pos _).le)
    fun i _ => ?_
  rw [← mul_assoc, mul_comm (_ ^ 2) (θ ^ 2), ← mul_pow, mul_one]
  exact choice_shift _ _ _

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.contrast_bound (hx : Follows P H u X) (G : ProbePlan) :
    HasLineBound P (H.contrastPath u G X) (G.timePath X) := by
  intro θ b
  let E : Events := fun n a => b ≤ θ * H.contrast u G n a - G.clock n a * θ ^ 2 / 2
  have he (n : ℕ) (a : Row n) (ha : E n a) :
      H.law u n a * exp b ≤ (H.tiltPlan u G θ).law 1 n a := by
    refine le_trans ?_ (H.tilt_lower u G θ a)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (H.law_pos u a).le
    exact le_trans ha (sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_two) (sq_nonneg θ)) zero_le_two) _)
  have he' := crossing_ratio (D := H.law u) (E := E) hx (H.coherent u)
    ((H.tiltPlan u G θ).coherent 1).superWeight (exp_pos b) he
  rw [ProbDist.sum_eq_one, one_div, ← exp_neg] at he'
  exact he'

end Rati.SLT.DiscountProbe.ProbePlan
