/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BlockContrast

/-! # Lower bounds on the likelihood of a population record

Center the likelihood ratio at a reference signal u. A tangent
bound for the exponential leaves only the mean signal in the score
term. The mean of one population or the midpoint of the two means
then cancels that term.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {u v : ℝ}

theorem mean_signal_bound (μ : Population) : |moment 1 μ| ≤ 1 := by
  have hh : ∀ᵐ x ∂(μ : Measure Signal), ‖power 1 x‖ ≤ (1 : ℝ) :=
    .of_forall fun x => by simpa [power, Real.norm_eq_abs] using signal_bound x
  simpa only [moment, populationMean, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const hh

def reference (m : ℕ) (d u : ℝ) := (choice (d*u)).iid m

theorem reference_pos (m : ℕ) (d u : ℝ) (a : Row m) : 0 < reference m d u a :=
  likelihood_pos (fun _ => d) a u

private theorem likelihood_floor (hd : |d| ≤ 1) (hu : |u| ≤ 1) (x : Signal) (a : Row m) :
    exp (score (fun _ => d) u a * (x.val - u) - 2 * info m d) * reference m d u a ≤
      (records m d).law x a := by
  rw [← le_div_iff₀ (reference_pos _ _ _ _)]
  change _ ≤ likelihood (fun _ => d) a x.val / likelihood (fun _ => d) a u
  rw [likelihood_ratio, Real.exp_le_exp]
  apply sub_le_sub_left
  have h := (divergence_bounds (d := fun _ : Fin m => d) (fun _ => hd) hu (signal_bound x)).2
  rw [← info_strength] at h
  have he : (x.val-u) ^ 2 ≤ (2 : ℝ)^2 := sq_le_sq.mpr
    ((abs_sub _ _).trans (by linarith [signal_bound x, le_abs_self (2 : ℝ)]))
  have hi : 0 ≤ info m d := by unfold info; positivity
  exact h.trans (by linarith [mul_le_mul_of_nonneg_left he hi])

/-- Retain the exponential at the average score using one tangent,
so there is no need to bound the observed sign sum. -/
theorem record_floor (hd : |d| ≤ 1) (hu : |u| ≤ 1) (μ : Population) (a : Row m) :
    exp (score (fun _ => d) u a * (moment 1 μ - u) - 2 * info m d) * reference m d u a ≤
      (records m d).population μ a := by
  let z := score (fun _ => d) u a
  let r := exp (z * (moment 1 μ - u) - 2 * info m d) * reference m d u a
  have hp : 0 ≤ r := mul_nonneg (exp_pos _).le (reference_pos _ _ _ _).le
  let f := fun x : Signal => (z * (power 1 x - moment 1 μ) + 1) * r
  have hi : Integrable f (μ : Measure Signal) :=
    ((((power_integrable 1 μ).sub (integrable_const _)).const_mul _).add
      (integrable_const _)).mul_const _
  have h (x : Signal) : f x ≤ (records m d).law x a := by
    refine le_trans ?_ (likelihood_floor hd hu x a)
    refine (mul_le_mul_of_nonneg_right (add_one_le_exp _) hp).trans_eq ?_
    unfold r power
    rw [pow_one, ← mul_assoc, ← exp_add]
    congr 2
    unfold z
    ring
  have he := integral_mono hi ((records m d).integrable _ a) h
  unfold f at he
  have hg : Integrable (fun x => z * (power 1 x - moment 1 μ)) (μ : Measure Signal) :=
    ((power_integrable _ _).sub (integrable_const _)).const_mul _
  rw [integral_mul_const, integral_add hg (integrable_const _),
    integral_const_mul, integral_sub (power_integrable _ _) (integrable_const _)] at he
  simp only [integral_const, probReal_univ, one_smul, moment, populationMean, sub_self,
    mul_zero, zero_add, one_mul] at he
  exact he

theorem centered_floor (hd : |d| ≤ 1) (μ : Population) (a : Row m) :
    exp (-2 * info m d) * reference m d (moment 1 μ) a ≤ (records m d).population μ a := by
  simpa only [sub_self, mul_zero, zero_sub, neg_mul] using
    record_floor hd (mean_signal_bound μ) μ a

theorem affinity_floor (hd : |d| ≤ 1) (m : ℕ) (μ ν : Population) :
    exp (-2 * info m d) ≤ bhattacharyya ((records m d).population μ)
      ((records m d).population ν) := by
  let u := (moment 1 μ + moment 1 ν) / 2
  have hu : |u| ≤ 1 := by
    unfold u
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num)]
    exact (abs_add_le _ _).trans (by linarith [mean_signal_bound μ, mean_signal_bound ν])
  have he : exp (-2 * info m d) = ∑ a, exp (-2 * info m d) * reference m d u a := by
    rw [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
  rw [he]
  refine Finset.sum_le_sum fun a _ => ?_
  refine (Real.sqrt_sq (mul_nonneg (exp_pos _).le
    (reference_pos _ _ _ a).le)).symm.trans_le (sqrt_le_sqrt ?_)
  have h := mul_le_mul (record_floor hd hu μ a) (record_floor hd hu ν a)
    (mul_nonneg (exp_pos _).le (reference_pos _ _ _ _).le) (ProbDist.nonneg _ _)
  refine le_trans (le_of_eq ?_) h
  rw [sq, mul_mul_mul_comm, mul_mul_mul_comm _ (reference m d u a) _ (reference m d u a),
    ← exp_add, ← exp_add]
  congr 2
  unfold u
  ring

end Rati.SLT.DiscountProbe.FreshPanel
