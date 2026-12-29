/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ProductMoments

/-!
# Sending one bit through an arbitrary known finite channel

Under a fair input, score the output by the posterior mean of
the signed bit. The mean square score is both the single-use
second-moment cost in a testing converse and the signal available
to estimate a population average. Outputs of zero mass contribute zero.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

variable {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ)

def reference : ProbDist Y ℝ :=
  ProbDist.mix (1/2) (by norm_num) (by norm_num) (K false) (K true)

def score (y : Y) := (K true y - K false y) / (K true y + K false y)

def strength := (reference K).expect fun y => score K y ^ 2

theorem weighted_score (y : Y) :
    reference K y * score K y = (K true y - K false y) / 2 := by
  have a := (K true).nonneg y
  have b := (K false).nonneg y
  unfold reference score
  rw [ProbDist.mix_apply]
  rcases (add_nonneg a b).eq_or_lt with e | e
  · rw [show K true y = 0 by linarith, show K false y = 0 by linarith]
    simp
  field_simp
  ring

theorem score_bound (y : Y) : |score K y| ≤ 1 := by
  have a := (K true).nonneg y
  have b := (K false).nonneg y
  unfold score
  rcases (add_nonneg a b).eq_or_lt with e | e
  · rw [← e]
    simp
  rw [abs_div, abs_of_pos e, div_le_one e, abs_le]
  constructor <;> linarith

theorem centered : (reference K).expect (score K) = 0 := by
  simp only [ProbDist.expect, weighted_score, ← Finset.sum_div, Finset.sum_sub_distrib,
    ProbDist.sum_eq_one, sub_self, zero_div]

theorem strength_mem : strength K ∈ Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun y _ => mul_nonneg ((reference K).nonneg _) (sq_nonneg _),
    le_trans ((reference K).expect_mono (g := fun _ => 1) ?_) ((reference K).expect_const 1).le⟩
  exact fun y => (sq_le_one_iff_abs_le_one _).mpr (score_bound K y)

theorem strength_formula :
    strength K = ∑ y, (K true y - K false y) ^ 2 / (2 * (K true y + K false y)) := by
  apply Finset.sum_congr rfl
  intro y _
  change reference K y * score K y ^ 2 = _
  rw [sq, ← mul_assoc, weighted_score]
  unfold score
  rw [div_mul_div_comm, sq]

/-- A population whose input is true with probability p has density
1 + (2p−1) score with respect to the reference output. -/
def density (p : ProbDist Bool ℝ) (y : Y) := 1 + (2 * p true - 1) * score K y

theorem output (p : ProbDist Bool ℝ) (y : Y) :
    p.bind K.kernel y = reference K y * density K p y := by
  have e := p.sum_eq_one
  rw [Fintype.sum_bool] at e
  rw [ProbDist.bind_apply, Fintype.sum_bool, density, mul_add, mul_one,
    mul_left_comm, weighted_score, reference, ProbDist.mix_apply,
    show p false = 1 - p true by linarith only [e]]
  ring

theorem expect_score (p : ProbDist Bool ℝ) :
    (p.bind K.kernel).expect (score K) = (2 * p true - 1) * strength K := by
  calc
    _ = (reference K).expect (fun y => score K y + (2 * p true - 1) * score K y ^ 2) := by
      apply Finset.sum_congr rfl
      intro y _
      rw [output, density]
      ring
    _ = _ := by rw [ProbDist.expect_add, centered, zero_add, ProbDist.expect_const_mul]; rfl

theorem bias (p : ProbDist Bool ℝ) : |2 * p true - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [p.nonneg true, p.le_one true]

theorem density_moment (p : ProbDist Bool ℝ) :
    (reference K).expect (fun y => density K p y ^ 2) ≤ 1 + strength K := by
  have e : (reference K).expect (fun y => density K p y ^ 2) =
      (reference K).expect (fun y =>
        1 + (2 * (2 * p true - 1)) * score K y + (2 * p true - 1)^2 * score K y ^ 2) := by
    apply ProbDist.expect_congr
    intro y
    unfold density
    ring
  rw [e, ProbDist.expect_add, ProbDist.expect_add, ProbDist.expect_const,
    ProbDist.expect_const_mul, ProbDist.expect_const_mul, centered, mul_zero, add_zero]
  exact add_le_add le_rfl (mul_le_of_le_one_left (strength_mem K).1
    ((sq_le_one_iff_abs_le_one _).mpr (bias p)))

theorem score_moment (p : ProbDist Bool ℝ) :
    (p.bind K.kernel).expect (fun y => score K y ^ 2) ≤ 2 * strength K := by
  unfold strength
  rw [ProbDist.expect, ProbDist.expect, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [output, ← mul_assoc 2]
  have a := abs_mul (2 * p true - 1) (score K y)
  have b := (mul_le_of_le_one_left (abs_nonneg (score K y)) (bias p)).trans (score_bound K y)
  rw [← a] at b
  have c : density K p y ≤ 2 := by unfold density; linarith [(abs_le.mp b).2]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left c ((reference K).nonneg y)

end Rati.Learning.BinaryLink
