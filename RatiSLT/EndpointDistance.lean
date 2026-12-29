/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointMoments

/-! # A quadratic upper bound from the endpoint

Expand the squared density discrepancy about the law of a pure
record. Factoring out the mean displacement before summing
the binomial expansion keeps the bound quadratic in the gap.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {L s₀ : ℝ}

theorem endpoint_comparison (m : ℕ) (d : ℝ) (μ : Population) :
    recordContrast m d (point high) μ ≤
    ((records m d).population (point high)).referenceDistance
      ((records m d).population (point high)) ((records m d).population μ) := by
  exact Finset.sum_le_sum fun y _ => div_le_div_of_nonneg_left
    (sq_nonneg _) (record_positive _ y _)
    (le_add_of_nonneg_right (((records m d).population μ).nonneg y))

theorem endpoint_reference_binomial (m : ℕ) (d : ℝ) (μ : Population) :
    ((records m d).population (point high)).referenceDistance
      ((records m d).population (point high)) ((records m d).population μ) ≤
      (((2 * |d| * cosh d) ^ 2 + 1) ^ m - 1) * meanGap μ ^ 2 := by
  let p := (records m d).population (point high)
  let q := (records m d).population μ
  change p.referenceDistance p q ≤ _
  have he : p = (choice d).iid m := by
    rw [show p = _ from records_point m d high, show high.val = 1 from rfl, mul_one]
  conv => lhs; arg 1; rw [he]
  unfold p q
  rw [reference_expansion_at, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one, add_sub_cancel_right,
    centeredMoment, integral_const, probReal_univ, one_smul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, one_mul, add_zero, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((centered_endpoint d j μ).trans (le_abs_self _)))
    (Nat.cast_nonneg (m.choose (j+1)))).trans_eq ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (j + 1)]
  ring

theorem endpoint_binomial (m : ℕ) (d : ℝ) (μ : Population) :
    recordContrast m d (point high) μ ≤
      (((2 * |d| * cosh d) ^ 2 + 1) ^ m - 1) * meanGap μ ^ 2 := by
  exact (endpoint_comparison m d μ).trans (endpoint_reference_binomial m d μ)

/-- A common constant works for every record with m d² ≤ L². -/
theorem endpoint_reference_distance (hL : 0 ≤ L) (hi : info m d ≤ L ^ 2) (μ : Population) :
    ((records m d).population (point high)).referenceDistance
      ((records m d).population (point high)) ((records m d).population μ) ≤
      (4 * cosh L ^ 2 * exp (4 * cosh L ^ 2 * L ^ 2)) * info m d * meanGap μ ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact (endpoint_reference_binomial 0 d μ).trans (by simp [info])
  have hd : |d| ≤ L := by
    apply le_of_sq_le_sq _ hL
    rw [sq_abs]
    exact (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hm : 1 ≤ (m : ℝ))).trans hi
  let A := 4 * cosh L ^ 2
  have ha : 0 ≤ A := by unfold A; positivity
  have hu : (2 * |d| * cosh d) ^ 2 ≤ A * d ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
    refine (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (cosh_pos d).le (cosh_le_cosh.mpr (hd.trans (le_abs_self _))) _)
      (by positivity)).trans_eq ?_
    unfold A
    ring
  have hb := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 * |d| * cosh d) ^ 2 + 1)
    ((add_le_add_left hu _).trans (add_one_le_exp _)) m
  rw [← exp_nat_mul, show (m : ℝ) * (A * d ^ 2) = A * info m d by unfold info; ring] at hb
  let z := A * info m d
  have hn : 0 ≤ z := by unfold z info; positivity
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
  rw [← exp_add, neg_add_cancel, exp_zero] at he
  have hv : exp z - 1 ≤ z * exp z := by linarith only [he]
  refine (endpoint_reference_binomial m d μ).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine ((sub_le_sub hb (le_refl (1 : ℝ))).trans hv).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi ha)) hn).trans_eq ?_
  unfold z A
  ring

/-- A common constant works for every record with m d² ≤ L². -/
theorem endpoint_distance (hL : 0 ≤ L) (hi : info m d ≤ L ^ 2) (μ : Population) :
    recordContrast m d (point high) μ ≤
      (4 * cosh L ^ 2 * exp (4 * cosh L ^ 2 * L ^ 2)) * info m d * meanGap μ ^ 2 := by
  exact (endpoint_comparison m d μ).trans (endpoint_reference_distance hL hi μ)

end Rati.SLT.DiscountProbe.FreshPanel
