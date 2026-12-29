/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchUnits

/-! # Shift costs in squared resolution units

Every t up to B/9 corresponds to an admissible shift sqrt(t/B)
when C is at least two. Squared distances from the endpoint
are comparable to M + t in these units.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule} {a c u : ℝ}

theorem switch_shift (ha : 0 < a) (hc : 2 ≤ c) (ht : u ∈ Icc (0 : ℝ) (a / 9)) :
    ∃ v : ℝ, 0 ≤ v ∧ switchPoint c + 2 * v ≤ 1 ∧ a * v ^ 2 = u := by
  have hh : switchPoint c ≤ 1 / 3 := by
    rw [switchPoint, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : √(u / a) ≤ 1 / 3 := by
    rw [sqrt_le_iff]
    exact ⟨by norm_num, (div_le_iff₀ ha).mpr (by linarith [ht.2])⟩
  refine ⟨√(u / a), sqrt_nonneg _, by linarith only [hh, he], ?_⟩
  rw [sq_sqrt (div_nonneg ht.1 ha.le), mul_div_cancel₀ _ ha.ne']

theorem switch_scaled_lower (hi : BoundedInfo S) :
    ∃ b > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ), 2 ≤ c →
      ∀ t ∈ Icc 0 (S.exposure n / 9),
        min (p.val * exp (-(b * (switchDistance (S.exposure n) c + t))))
          (2 * switchUnit p (S.exposure n) c * t) ≤ switchRisk S p n c := by
  obtain ⟨A, hA, hl⟩ := switch_shift_lower hi
  refine ⟨8 * A, by positivity, fun n hn p c hc t ht => ?_⟩
  obtain ⟨v, hv, hh, rfl⟩ := switch_shift hn hc ht
  refine le_trans ?_ (hl n p c v (by linarith) hv hh)
  refine min_le_min (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) p.property.1) ?_
  · rw [neg_mul, neg_le_neg_iff, switchDistance]
    have h : (switchPoint c + 2 * v) ^ 2 ≤ 8 * (switchPoint c ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (switchPoint c - 2 * v)]
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos hA hn).le]
  unfold switchUnit
  exact le_of_eq (by field_simp)

theorem switch_scaled_upper (hi : BoundedInfo S) :
    ∃ b > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (p : unitInterval) (c : ℝ), 2 ≤ c →
      ∀ t ∈ Icc 0 (S.exposure n / 9),
        switchRisk S p n c ≤ 4 * p.val * exp (-(b * (switchDistance (S.exposure n) c + t))) +
          4 * switchUnit p (S.exposure n) c * (2 / b + t) := by
  obtain ⟨b, hb, hu⟩ := switch_shift_upper hi
  refine ⟨b, hb, fun n hn p c hc t ht => ?_⟩
  obtain ⟨v, hv, hh, rfl⟩ := switch_shift hn hc ht
  have hc' := zero_le_two.trans hc
  refine (hu n hn p c v hc' hv hh).trans (add_le_add
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mul_nonneg (by norm_num) p.property.1)) ?_)
  · rw [neg_mul, neg_le_neg_iff, switchDistance]
    have h : switchPoint c ^ 2 + v ^ 2 ≤ (switchPoint c + v) ^ 2 := by
      linarith only [mul_nonneg (switch_mem hc').1 hv]
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos hb hn).le]
  unfold switchUnit
  exact le_of_eq (by field_simp)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
