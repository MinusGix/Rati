/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReflectedMoment

/-! # Fisher information for the contamination fraction

Compute the information at zero contamination exactly.
In a weak record it is asymptotic to four times the sum
of squared mismatches, uniformly in the record length.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}

def recordFisher (m : ℕ) (d : ℝ) :=
  let p := (records m d).population (point high)
  p.referenceDistance p ((records m d).population (point low))

theorem recordFisher_eq (m : ℕ) (d : ℝ) :
    recordFisher m d = (1 + 4 * sinh d ^ 2) ^ m - 1 := by
  have he := record_moment m 2 d
  rw [ratioMoment_two (fun a => record_positive _ a _),
    show (1 - 2 * ((2 : ℕ) : ℝ)) * d = -(3 * d) by norm_num,
    cosh_neg, cosh_three_mul] at he
  have hs : (4 * cosh d ^ 3 - 3 * cosh d) / cosh d = 1 + 4 * sinh d ^ 2 := by
    rw [div_eq_iff (cosh_pos d).ne']
    linear_combination 4 * cosh d * cosh_sq_sub_sinh_sq d
  rw [hs] at he
  unfold recordFisher
  rw [← he]
  ring

theorem recordFisher_lower (m : ℕ) (d : ℝ) :
    4 * info m d ≤ recordFisher m d := by
  have hd : d ^ 2 ≤ sinh d ^ 2 := by
    rcases le_total 0 d with h|h
    · exact pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) 2
    have he := pow_le_pow_left₀ (neg_nonneg.mpr h) (self_le_sinh_iff.mpr (neg_nonneg.mpr h)) 2
    simpa only [sinh_neg, neg_sq] using he
  rw [recordFisher_eq, info, le_sub_iff_add_le]
  refine le_trans ?_ (one_add_mul_le_pow
    (show -2 ≤ 4 * sinh d ^ 2 by nlinarith [sq_nonneg (sinh d)]) m)
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)]

theorem reflected_base_upper (d : ℝ) : 1 + 4 * sinh d ^ 2 ≤ exp (4 * d ^ 2) := by
  have hh := cosh_le_exp_half_sq (2 * d)
  rw [cosh_two_mul, show (2 * d) ^ 2 / 2 = 2 * d ^ 2 by ring] at hh
  rw [show 4 * d ^ 2 = (2 : ℕ) * (2 * d ^ 2) by norm_num; ring, exp_nat_mul]
  linarith only [hh, cosh_sq_sub_sinh_sq d, sq_nonneg (exp (2 * d ^ 2) - 1)]

theorem recordFisher_upper (m : ℕ) (d : ℝ) :
    recordFisher m d ≤ exp (4 * info m d) - 1 := by
  rw [recordFisher_eq, info, mul_left_comm (4 : ℝ), exp_nat_mul]
  gcongr
  exact reflected_base_upper d

theorem exp_excess_le {x : ℝ} (hx : x ≤ L) (h : 0 ≤ x) :
    exp x - 1 ≤ exp L * x := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add, add_neg_cancel, exp_zero] at he
  linarith only [he, mul_le_mul_of_nonneg_right (exp_le_exp.mpr hx) h]

theorem recordFisher_bounds (hi : info m d ≤ L) :
    4 * info m d ≤ recordFisher m d ∧
      recordFisher m d ≤ 4 * exp (4 * L) * info m d := by
  refine ⟨recordFisher_lower _ _, (recordFisher_upper _ _).trans ?_⟩
  exact (exp_excess_le (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 4))
    (by unfold info; positivity)).trans_eq (by ring)

theorem record_third_excess (hi : info m d ≤ L) :
    ratioMoment ((records m d).population (point high))
      ((records m d).population (point low)) 3 - 1 ≤
        25 / 2 * exp (25 / 2 * L) * info m d := by
  have he := record_moment_bound m 3 d
  norm_num at he
  refine (sub_le_sub he (le_refl (1 : ℝ))).trans ?_
  exact (exp_excess_le (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 25 / 2))
    (by unfold info; positivity)).trans_eq (by ring)

end Rati.SLT.DiscountProbe.FreshPanel
