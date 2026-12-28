/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Identifiability
import RatiSLT.Finite
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import RatiSLTExamples.ProbeRates

/-!
# Discount mismatch as a reward probe

The demonstrator plans with discount `1/2 - y/4`, then samples a Boltzmann action.
The reward is a pure potential-based shaping term with coefficient `x` at discount
`1/2`. The action law depends on the product `x*y`. The data law at the origin is
a fair coin, and both actions have positive probability under every hypothesis.

Here `x` matters for recovering the reward or transferring to a different discount.
At the original discount all these rewards are policy equivalent.
-/

noncomputable section

namespace Rati.SLT.DiscountProbe

open Rati.Irrationality Rati.Learning Rati.Math SingularLearningTheory

def sign (a : Bool) : ℝ := if a then 1 else -1

/-- No baseline reward. Action `a` deterministically sets the next state to `a`. -/
def world : MDP Bool Bool ℝ where
  trans _ a := ProbDist.dirac a
  reward _ _ _ := 0
  gamma := 1 / 2
  gamma_nonneg := by norm_num
  gamma_lt_one := by norm_num

def potential (x : ℝ) (s : Bool) := 4 * x * sign s

def discount (y : ℝ) := 1 / 2 - y / 4

theorem valid_discount {y : ℝ} (hy : |y| ≤ 1) : 0 ≤ discount y ∧ discount y < 1 := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp hy
  unfold discount
  constructor <;> linarith

def planner (y : ℝ) : BellmanSpec Bool Bool ℝ :=
  withNaiveBoltzmann 1 (BellmanSpec.rational (discount y))

theorem planner_lipschitz {y : ℝ} (hy : |y| ≤ 1) :
    (planner y).IsLipschitz (discount y) :=
  BellmanSpec.withExecutionPolicy_isLipschitz (boltzPolicy 1)
    (BellmanSpec.rational_isLipschitz (valid_discount hy).1)

def choice (z : ℝ) : ProbDist Bool ℝ := boltzPolicy 1 (fun a => sign a * z)

/-- The exact fixed-point policy is independent of the starting state.
The discounted continuation cancels all but the mismatch part of the shaping term. -/
theorem fixedPointPolicy_eq_choice (x : ℝ) {y : ℝ} (hy : |y| ≤ 1) (s : Bool) :
    (planner y).fixedPointPolicy (planner_lipschitz hy) (valid_discount hy).2
      (world.pbrs (potential x)) s = choice (x * y) := by
  let M := world.pbrs (potential x)
  let V := (planner y).fixedPointVal (planner_lipschitz hy) (valid_discount hy).2 M
  let q := fun a => world.gamma * potential x a + discount y * V a
  have hQ (t : Bool) :
      (planner y).qVal M V t = fun a => q a + -potential x t := by
    funext a
    simp only [planner, withNaiveBoltzmann, BellmanSpec.withExecutionPolicy,
      BellmanSpec.rational, BellmanSpec.qVal, M, MDP.pbrs, world, ProbDist.expect_dirac, id_eq, q]
    ring
  have hV (t : Bool) : V t = finMax q + -potential x t := by
    have hf := congrFun (BellmanSpec.bellmanOp_fixedPointVal
      (planner_lipschitz hy) (valid_discount hy).2 M) t
    change finMax ((planner y).qVal M V t) = V t at hf
    rw [← hf, hQ, finMax_add_const]
  have hq (a : Bool) : q a = sign a * (x * y) + discount y * finMax q := by
    change world.gamma * potential x a + discount y * V a = _
    rw [hV]
    unfold world potential discount
    dsimp only
    ring
  change boltzPolicy 1 ((planner y).qVal M V s) = _
  rw [hQ, boltzPolicy_shift, funext hq, boltzPolicy_shift]
  rfl

theorem choice_pos (z : ℝ) (a : Bool) : 0 < choice z a := by
  simp only [choice, boltzPolicy_apply, Fintype.sum_bool]
  positivity

theorem choice_zero : choice 0 = ProbDist.uniform := by
  ext a
  simp [choice, ProbDist.uniform_apply]

/-- The fluctuation about the expected log likelihood ratio is linear in the observable sign. -/
theorem log_ratio (z : ℝ) (a : Bool) :
    Real.log (choice 0 a / choice z a) = Real.log (Real.cosh z) - sign a * z := by
  have heq : choice 0 a / choice z a = Real.cosh z / Real.exp (sign a * z) := by
    simp [choice, sign, Real.cosh_eq]
    field_simp
  rw [heq, Real.log_div (Real.cosh_pos _).ne' (Real.exp_pos _).ne', Real.log_exp]

theorem kl_choice (z : ℝ) :
    klDiv (choice 0) (choice z) = Real.log (Real.cosh z) := by
  simp only [klDiv, Fintype.sum_bool, log_ratio]
  simp [choice_zero, ProbDist.uniform_apply, sign]
  ring

theorem log_cosh_bounds {z : ℝ} (hz : |z| ≤ 1) :
    z ^ 2 / 3 ≤ Real.log (Real.cosh z) ∧ Real.log (Real.cosh z) ≤ z ^ 2 / 2 := by
  constructor
  · have h : 1 + z ^ 2 / 2 ≤ Real.cosh z := by
      have h := (Real.hasSum_cosh z).summable.sum_le_tsum (Finset.range 2)
        (fun i _ => div_nonneg (by rw [pow_mul]; positivity) (by positivity))
      rw [(Real.hasSum_cosh z).tsum_eq] at h
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hsq : z ^ 2 ≤ 1 := by nlinarith [sq_abs z, abs_nonneg z]
    have hp : 0 < 1 + z ^ 2 / 2 := by positivity
    apply le_trans _ (Real.log_le_log hp h)
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr hsq)]
  · exact (Real.log_le_iff_le_exp (Real.cosh_pos z)).mpr (Real.cosh_le_exp_half_sq z)

open ProbeRates Asymptotics Filter MeasureTheory

/-- Population loss for any parametrization of the binary Boltzmann policy
whose reference action law is fair. -/
theorem excessLoss_choice (u : W → ℝ) (hu : u 0 = 0) (w : W) :
    excessLoss (choice 0).toPMF.toMeasure (fun v => (choice (u v)).prob) 0 w =
      Real.log (Real.cosh (u w)) := by
  have h (v : W) : AbsCont (choice 0) (choice (u v)) := fun a _ => (choice_pos _ a).ne'
  rw [excessLoss_eq_klDiv_sub _ (fun v => choice (u v)) (h 0) (h w)]
  simp [kl_choice, hu]

/-- A known mismatch leaves the second coordinate as an independent spectator.
Keeping the same prior box allows a direct comparison with unknown mismatch. -/
def knownLoss (y : ℝ) (w : W) := Real.log (Real.cosh (w 0 * y))

/-- If the discount matches, even an infinite stream of actions carries no
information about the potential. -/
theorem matched (x : ℝ) (s : Bool) :
    (planner 0).fixedPointPolicy (planner_lipschitz (by simp))
      (valid_discount (by simp)).2 (world.pbrs (potential x)) s = ProbDist.uniform := by
  rw [fixedPointPolicy_eq_choice x (y := 0) (by simp), mul_zero, choice_zero]

/-- Unknown mismatch. -/
def loss (w : W) := Real.log (Real.cosh (w 0 * w 1))

theorem abs_coord_le {w : W} (hw : w ∈ box) (i : Fin 2) : |w i| ≤ 1 :=
  abs_le.mpr (hw i (Set.mem_univ i))

theorem abs_prod_le {w : W} (hw : w ∈ box) : |w 0 * w 1| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_coord_le hw 1)).trans (abs_coord_le hw 0)

private theorem loss_exponents {a l m : ℝ} (h : HasLLCExponentsOn (prior a) box base l m) :
    HasLLCExponentsOn (prior a) box loss l m := by
  refine h.of_bounded_unit' (by norm_num : (0 : ℝ) < 1/3)
    (by norm_num : (0 : ℝ) < 1/2) ?_ ?_
  · intro w hw
    have h := (log_cosh_bounds (abs_prod_le hw)).1
    rw [mul_pow] at h
    unfold base loss
    linarith
  · intro w hw
    have h := (log_cosh_bounds (abs_prod_le hw)).2
    rw [mul_pow] at h
    unfold base loss
    linarith

theorem loss_plain : HasLLCExponentsOn (prior 0) box loss (1/2) 2 :=
  loss_exponents base_plain

theorem loss_weighted : HasLLCExponentsOn (prior 2) box loss (1/2) 1 :=
  loss_exponents base_weighted

theorem loss_measurable : Measurable loss := by unfold loss; fun_prop
theorem loss_nonneg (w : W) : 0 ≤ loss w := Real.log_nonneg (Real.one_le_cosh _)

theorem abs_known_le {y : ℝ} (hy : |y| ≤ 1) {w : W} (hw : w ∈ box) :
    |w 0 * y| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans (abs_coord_le hw 0)

theorem known_exponents {a y : ℝ} (ha : 0 ≤ a) (hy : |y| ≤ 1) (hne : y ≠ 0) :
    HasLLCExponentsOn (prior a) box (knownLoss y) ((a+1)/2) 1 := by
  refine (xSq_exponents ha).of_bounded_unit' (by positivity : 0 < y ^ 2 / 3)
    (by positivity : 0 < y ^ 2 / 2) ?_ ?_
  · intro w hw
    have h := (log_cosh_bounds (abs_known_le hy hw)).1
    rw [mul_pow] at h
    unfold knownLoss
    linarith
  · intro w hw
    have h := (log_cosh_bounds (abs_known_le hy hw)).2
    rw [mul_pow] at h
    unfold knownLoss
    linarith

/-- With unknown mismatch, the squared reward error decays only logarithmically
under the population Gibbs posterior at the crossing. -/
theorem unknown_rate : posteriorCost loss =Θ[atTop] fun s : ℝ => (Real.log s)⁻¹ := by
  have h := cost_rate loss_plain loss_weighted loss_measurable loss_nonneg
  norm_num [Real.rpow_neg_one] at h
  exact h

/-- Any fixed, known, nonzero mismatch gives an inverse sample size rate.
The constants may depend on the magnitude of the mismatch. -/
theorem known_rate {y : ℝ} (hy : |y| ≤ 1) (hne : y ≠ 0) :
    posteriorCost (knownLoss y) =Θ[atTop] fun s : ℝ => s⁻¹ := by
  have h := cost_rate (known_exponents (a := 0) le_rfl hy hne)
    (known_exponents (a := 2) (by norm_num) hy hne) (by unfold knownLoss; fun_prop)
    (fun _ => Real.log_nonneg (Real.one_le_cosh _))
  norm_num [Real.rpow_neg_one] at h
  exact h

/-- The second moment of the likelihood fluctuation is exactly z².
Including the squared mean gives z² + (log cosh z)². -/
theorem second_moment (z : ℝ) :
    (∫ a, Real.log (choice 0 a / choice z a) ^ 2 ∂(choice 0).toPMF.toMeasure) =
      z ^ 2 + Real.log (Real.cosh z) ^ 2 := by
  rw [ProbDist.integral_toPMF]
  simp only [ProbDist.expect, Fintype.sum_bool, log_ratio]
  simp [choice_zero, ProbDist.uniform_apply, sign]
  ring

/-- Relative finite variance for any bounded signal. This controls empirical
loss fluctuations uniformly even where the population KL vanishes. -/
theorem rfv_choice (u : W → ℝ) (hu : u 0 = 0) (hb : ∀ w ∈ box, |u w| ≤ 1) :
    RelativelyFiniteVariance (choice 0).toPMF.toMeasure (fun v => (choice (u v)).prob) 0 box := by
  refine ⟨1/4, by norm_num, fun w hw => ⟨MemLp.of_discrete, ?_⟩⟩
  rw [excessLoss_choice u hu]
  simp only [logDensityRatio, hu]
  rw [second_moment]
  have hz := hb w hw
  obtain ⟨hl, hu'⟩ := log_cosh_bounds hz
  have hz' : u w ^ 2 ≤ 1 := by nlinarith [sq_abs (u w), abs_nonneg (u w)]
  have h₀ := Real.log_nonneg (Real.one_le_cosh (u w))
  have h₁ : Real.log (Real.cosh (u w)) ≤ 1 := by linarith
  nlinarith

end Rati.SLT.DiscountProbe
