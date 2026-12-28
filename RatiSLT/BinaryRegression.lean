/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductMoments
import RatiSLT.ProbeRisk

/-!
# Independent binary choices with linear predictors

Each action has log odds twice its predictor. The log likelihood ratio
is an exact score term minus the KL divergence. For orthogonal design
columns, the latter is comparable to a diagonal quadratic form even when
some columns are zero. There are no rank or conditioning assumptions.
-/

noncomputable section
namespace Rati.SLT.BinaryRegression

open Rati.Learning DiscountProbe Finset

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Linear predictor for a design specified by columns. -/
def predict (b : J → ι → ℝ) (z : J → ℝ) (i : ι) := ∑ j, b j i * z j

def Orthogonal (b : J → ι → ℝ) : Prop :=
  ∀ j k, j ≠ k → ∑ i, b j i * b k i = 0

/-- Score for perturbing a vector of predictors in direction d. -/
def projection (v d : ι → ℝ) (x : ι → Bool) : ℝ :=
  ∑ i, d i * (sign (x i) - Real.tanh (v i))

theorem projection_zero (d : ι → ℝ) (x : ι → Bool) :
    projection 0 d x = score d 0 x := by simp [projection, score, scoreTerm]

omit [Fintype ι] in
theorem predict_sub (b : J → ι → ℝ) (z w : J → ℝ) :
    predict b w - predict b z = predict b (w - z) := by
  ext i
  simp [predict, mul_sub, sum_sub_distrib]

theorem projection_predict (v : ι → ℝ) (b : J → ι → ℝ) (z : J → ℝ)
    (x : ι → Bool) :
    projection v (predict b z) x = ∑ j, projection v (b j) x * z j := by
  simp only [projection, predict, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

variable {b : J → ι → ℝ}

theorem Orthogonal.energy (hb : Orthogonal b) (z : J → ℝ) :
    strength (predict b z) = ∑ j, strength (b j) * z j ^ 2 := by
  have h (i : ι) : predict b z i ^ 2 =
      ∑ j, ∑ k, b j i * b k i * (z j * z k) := by
    simp only [predict, sq, sum_mul, mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  unfold strength
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm, sum_eq_single j]
  · simp only [sq, sum_mul]
  · intro k _ hkj
    rw [← sum_mul, hb j k hkj.symm, zero_mul]
  · simp

variable [DecidableEq ι]

/-- Joint law at a vector of half log odds. -/
def law (v : ι → ℝ) : ProbDist (ι → Bool) ℝ :=
  ProbDist.pi (Y := fun _ => Bool) fun i => choice (v i)

theorem law_pos (v : ι → ℝ) (x : ι → Bool) : 0 < law v x :=
  prod_pos fun _ _ => choice_pos _ _

theorem continuous_law (x : ι → Bool) : Continuous (fun v => law v x) := by
  simp only [law, ProbDist.pi_apply]
  apply continuous_finsetProd
  intro i _
  let e (a : Bool) (v : ι → ℝ) := Real.exp (1 * (sign a * v i))
  have he (a : Bool) : Continuous (e a) := by unfold e; fun_prop
  simp only [choice, Rati.Irrationality.boltzPolicy_apply, Fintype.sum_bool]
  exact (he (x i)).div ((he true).add (he false)) fun _ =>
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'

theorem projection_moment (v d : ι → ℝ) :
    (law v).expect (fun x => projection v d x ^ 2) =
      ∑ i, d i ^ 2 * (1 - Real.tanh (v i) ^ 2) := by
  let f (i : ι) (a : Bool) := d i * (sign a - Real.tanh (v i))
  have hc (i : ι) : (choice (v i)).expect (f i) = 0 := by
    unfold f
    rw [ProbDist.expect_const_mul, ProbDist.expect_sub, expect_sign, ProbDist.expect_const]
    ring
  unfold projection law
  rw [ProbDist.expect_pi_sum_sq _ f hc]
  refine sum_congr rfl fun i _ => ?_
  simp only [f, mul_pow, sub_sq, sign_sq]
  rw [ProbDist.expect_const_mul, ProbDist.expect_add, ProbDist.expect_sub,
    ProbDist.expect_const, ProbDist.expect_const, ProbDist.expect_mul_const,
    ProbDist.expect_const_mul, expect_sign]
  ring

theorem projection_moment_le (v d : ι → ℝ) :
    (law v).expect (fun x => projection v d x ^ 2) ≤ strength d := by
  rw [projection_moment]
  exact sum_le_sum fun i _ =>
    mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg _))

theorem kl_eq (u v : ι → ℝ) :
    klDiv (law u) (law v) = ∑ i, klDiv (choice (u i)) (choice (v i)) :=
  klDiv_pi (Y := fun _ : ι => Bool) (p := fun i => choice (u i))
    (q := fun i => choice (v i)) (fun _ _ _ => (choice_pos _ _).ne')

theorem log_ratio (u v : ι → ℝ) (x : ι → Bool) :
    Real.log (law v x) - Real.log (law u x) =
      projection u (v - u) x - klDiv (law u) (law v) := by
  rw [kl_eq, projection, ← sum_sub_distrib]
  simp only [law, ProbDist.pi_apply, Real.log_prod (fun i _ => (choice_pos _ _).ne'),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := log_ratio_sub (v i) (u i) (x i)
  rw [Real.log_div (choice_pos _ _).ne' (choice_pos _ _).ne'] at h
  rw [h, kl_choice_eq, Pi.sub_apply]
  ring

theorem kl_bounds {u v : ι → ℝ} (hu : ∀ i, |u i| ≤ 1) (hv : ∀ i, |v i| ≤ 1) :
    curvature * strength (v - u) ≤ klDiv (law u) (law v) ∧
    klDiv (law u) (law v) ≤ strength (v - u) / 2 := by
  rw [kl_eq, strength, Finset.mul_sum, sum_div]
  exact ⟨sum_le_sum fun i _ => (kl_choice_bounds (hu i) (hv i)).1,
    sum_le_sum fun i _ => (kl_choice_bounds (hu i) (hv i)).2⟩

end Rati.SLT.BinaryRegression
