/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinarySurvival
import RatiSLT.ProjectionTails
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Two deterministic integrals for the scale of random evidence

Under the fair reference law, compare a binary mixture to two Laplace
integrals. Total squared predictor strength gives a lower bound by
reflection. The squared mean shift of a single linear statistic gives
an upper bound after discounting records with large fluctuations.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression DiscountProbe MeasureTheory Set Filter

variable {W : Type*} {n : ℕ} {t : ℝ} {d : Fin n → ℝ} {v : W → ℕ → ℝ}

def energy (v : W → ℕ → ℝ) (n : ℕ) (w : W) :=
  (∑ i ∈ Finset.range n, v w i ^ 2) / 2

def separation (v : W → ℕ → ℝ) (d : Fin n → ℝ) (t : ℝ) (w : W) :=
  drift (fun i : Fin n => v w i) d ^ 2 / (8 * t)

theorem separation_neg (v : W → ℕ → ℝ) (d : Fin n → ℝ) (t : ℝ) :
    separation (-v) d t = separation v d t := by
  ext w
  simp [separation, drift, Real.tanh_neg, Finset.sum_neg_distrib]

def penalty (d : Fin n → ℝ) (t : ℝ) (a : Row n) := projection 0 d a ^ 2 / (4 * t)

def screen (d : Fin n → ℝ) (t : ℝ) (a : Row n) := Real.exp (-penalty d t a)

theorem reference_eq_zero (n : ℕ) : reference n = law 0 := by
  change law (fun _ : Fin n => (0 : ℝ) * 0) = law 0
  simp only [mul_zero]
  rfl

theorem penalty_mean (ht : 0 < t) (hd : strength d ≤ t) :
    (reference n).expect (penalty d t) ≤ 1 / 4 := by
  rw [reference_eq_zero]
  unfold penalty
  simp only [div_eq_mul_inv]
  rw [ProbDist.expect_mul_const]
  have h := (projection_moment_le 0 d).trans hd
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4*t)⁻¹)).trans_eq ?_
  field_simp

theorem screen_mean (ht : 0 < t) (hd : strength d ≤ t) (v : W → ℕ → ℝ) (w : W) :
    (model v n w).expect (screen d t) ≤
      Real.exp (-separation v d t w) * Real.sqrt 2 := by
  let u (i : Fin n) := v w i
  have hl (a : Row n) : screen d t a ≤
      Real.exp (-separation v d t w) * Real.exp (projection u d a ^ 2 / (4*t)) := by
    rw [screen, ← Real.exp_add, Real.exp_le_exp, penalty, projection_shift u,
      separation, show (fun i : Fin n => v w i) = u from rfl]
    field_simp
    linarith only [sq_nonneg (2 * projection u d a + drift u d)]
  refine ((law u).expect_mono hl).trans ?_
  rw [ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left (projection_exp_square u d ht hd) (Real.exp_pos _).le

variable [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]

/-- Unnormalized evidence divided by the fair record probability. -/
def marginal (μ : Measure W) (v : W → ℕ → ℝ) := relative (weight μ v 1)

def mass (μ : Measure W) (K : W → ℝ) := ∫ w, Real.exp (-K w) ∂μ

theorem energy_measurable (hv : Measurable v) (n : ℕ) : Measurable (energy v n) := by
  unfold energy
  fun_prop

theorem separation_measurable (hv : Measurable v) (d : Fin n → ℝ) (t : ℝ) :
    Measurable (separation v d t) := by
  unfold separation drift
  simp only [Real.tanh_eq]
  fun_prop

theorem mass_integrable {K : W → ℝ} (hk : Measurable K) (hn : 0 ≤ K) :
    Integrable (fun w => Real.exp (-K w)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (hn _)

theorem marginal_nonneg (hv : Measurable v) (μ : Measure W) [IsFiniteMeasure μ]
    (n : ℕ) (a : Row n) : 0 ≤ marginal μ v n a :=
  mul_nonneg (by positivity) ((weight_coherent hv (integrable_const (1 : ℝ))
    (fun _ => zero_le_one)).nonneg n a)

theorem mass_sq_le (hv : Measurable v) (μ : Measure W) [IsFiniteMeasure μ] (n : ℕ) (a : Row n) :
    mass μ (energy v n) ^ 2 ≤ marginal μ v n a * marginal μ (-v) n a := by
  have hi : Integrable (fun w => (1 : W → ℝ) w * Real.exp (-energy v n w)) μ := by
    simpa only [Pi.one_apply, one_mul] using mass_integrable (μ := μ) (energy_measurable hv n)
      (fun w => by unfold energy; positivity)
  have hb (t : ℝ) : 0 ≤ marginal μ (-v) n a * (t*t) +
      (-2 * mass μ (energy v n)) * t + marginal μ v n a := by
    have h := integrate_reflection (g := 1) hv (integrable_const (μ := μ) (1 : ℝ))
      (fun _ => zero_le_one) n a t hi
      (fun w => by rw [energy, ← neg_div]; exact finite_reflection v n w a)
    simp only [Pi.one_apply, one_mul] at h
    unfold marginal mass
    linarith only [h]
  have he := discrim_le_zero hb
  unfold discrim at he
  linarith only [he]

omit [IsFiniteMeasure μ] in
theorem weighted_upper {g : W → ℝ} (hv : Measurable v) (hg : Integrable g μ) (hg₀ : 0 ≤ g)
    (ht : 0 < t) (hd : strength d ≤ t) {J : W → ℝ} (hj : Integrable J μ)
    (h : ∀ᵐ w ∂μ, g w * Real.exp (-separation v d t w) ≤ J w) :
    (reference n).expect (fun a => relative (weight μ v g) n a * screen d t a) ≤
      (∫ w, J w ∂μ) * Real.sqrt 2 := by
  rw [expect_test hv hg, ← integral_mul_const]
  have hi : Integrable (fun w => g w * (model v n w).expect (screen d t)) μ := by
    simp only [ProbDist.expect, Finset.mul_sum, ← mul_assoc]
    exact integrable_finsetSum _ fun a _ => (weighted_integrable hv hg n a).mul_const _
  refine integral_mono_ae hi (hj.mul_const _) ?_
  filter_upwards [h] with w hw
  refine (mul_le_mul_of_nonneg_left (screen_mean ht hd v w) (hg₀ w)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (by positivity)

theorem marginal_upper (hv : Measurable v) (μ : Measure W) [IsFiniteMeasure μ]
    (ht : 0 < t) (hd : strength d ≤ t) :
    (reference n).expect (fun a => marginal μ v n a * screen d t a) ≤
      mass μ (separation v d t) * Real.sqrt 2 := by
  refine weighted_upper (g := 1) hv (integrable_const _) (fun _ => zero_le_one) ht hd
    (mass_integrable (separation_measurable hv d t) (fun w => by unfold separation; positivity))
    (Eventually.of_forall fun w => ?_)
  simp

end Rati.SLT.BinaryEvidence
