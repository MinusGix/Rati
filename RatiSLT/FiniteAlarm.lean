/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AlarmEvidence
import RatiSLT.ObservedScore

/-! # A finite false-alarm bound independent of the atom

Under the pure population, every low decision either passes
a likelihood test or has a large score or atypical curvature.
Averaging the pointwise certificate only costs fourth moments.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology
open LikelihoodOrder

variable {I : Type*} [Fintype I] {r : I → ℝ} {s t z w J R Q F ε : ℝ}
    {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ} {B U : ℝ} {f : A → Bool}
variable {X : A → I → ℝ} {H : ℝ}

theorem curvature_test (h : 1 < |w ^ 2 * z|) : 1 ≤ w ^ 4 * z ^ 2 := by
  have he := one_le_pow₀ h.le (n := 2)
  rw [sq_abs, mul_pow, ← pow_mul] at he
  exact he

theorem ObservedScore.certificate (h : ObservedScore P X J H) (hf : Optimal P f B U w)
    (hb : 0 < B) (hu : 0 ≤ U) (hw : w ∈ Ioc (0 : ℝ) (1 / 2)) (ha : 1 ≤ w ^ 2 * J)
    (i : A) :
    (if f i then (0 : ℝ) else 1) ≤ exp (14 - w ^ 2 * J / 2) * exp (sampleLog (X i) w) +
      w ^ 4 * (observedInfo (X i) - J) ^ 2 + (w * (w ^ 2 * J)) ^ 4 * sampleFourth (X i) := by
  have h₄ := sampleFourth_nonneg (X i)
  cases he : f i with
  | true => simp only [ite_true]; positivity
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hp := hw.1
    have ht := mul_pos hp (zero_lt_one.trans_le ha)
    by_cases hr : ∀ j, |X i j| ≤ (w * (w ^ 2 * J))⁻¹
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rcases le_or_gt |w ^ 2 * (observedInfo (X i) - J)| 1 with hq | hq
      · have hm := hf.low_integral h.continuous hb hu he (h.positive i) (h.ratio i)
        have hk := alarm_evidence (J := J) (h.valid i) (inv_pos.mpr ht).le hr hw
          (by rw [← div_eq_mul_inv, div_le_one ht]; exact le_mul_of_one_le_right hp.le ha)
          (by rw [mul_right_comm, mul_inv_cancel₀ ht.ne']) hq hm
        refine le_add_of_le_of_nonneg ?_ (by positivity)
        rw [← exp_add, one_le_exp_iff]
        linarith only [hk]
      exact le_add_of_nonneg_of_le (by positivity) (curvature_test hq)
    push Not at hr
    obtain ⟨j, hj⟩ := hr
    exact le_add_of_nonneg_of_le (by positivity) (sampleFourth_test ht hj)

theorem ObservedScore.alarm (h : ObservedScore P X J H) (hf : Optimal P f B U w)
    (hb : 0 < B) (hu : 0 ≤ U) (hw : w ∈ Ioc (0 : ℝ) (1 / 2)) (ha : 1 ≤ w ^ 2 * J) :
    miss (P 0) f ≤ exp (14 - w ^ 2 * J / 2) +
      (w ^ 4 + (w * (w ^ 2 * J)) ^ 4) * H := by
  have hs : w ∈ Icc (0 : ℝ) 1 := ⟨hw.1.le, hw.2.trans (by norm_num)⟩
  refine ((P 0).expect_mono (h.certificate hf hb hu hw ha)).trans ?_
  rw [ProbDist.expect_add, ProbDist.expect_add, ProbDist.expect_const_mul,
    ProbDist.expect_const_mul, ProbDist.expect_const_mul, h.mgf ⟨w, hs⟩, mul_one,
    add_mul, ← add_assoc]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h.variance (by positivity)))
    (mul_le_mul_of_nonneg_left h.fourth (by positivity))

end Rati.SLT.Switch
