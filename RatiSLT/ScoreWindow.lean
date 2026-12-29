/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreRisk

/-! # The unit variance term and the squared displacement term

A fourth moment bound controls truncation, uniformly over
the score law.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {p : ProbDist A ℝ} {X : A → ℝ}
    {M b x t u a d K : ℝ}

structure UnitScore (p : ProbDist A ℝ) (X : A → ℝ) (K : ℝ) : Prop where
  mean : p.expect X = 0
  second : p.expect (fun y => X y ^ 2) = 1
  fourth : p.expect (fun y => X y ^ 4) ≤ K

theorem UnitScore.square (h : UnitScore p X K) (b : ℝ) :
    p.expect (fun y => (b - X y) ^ 2 / 2) = (1 + b ^ 2) / 2 := by
  have he : (fun y => (b - X y) ^ 2 / 2) =
      fun y => (b ^ 2 - 2 * b * X y + X y ^ 2) * (1 / 2) := by funext y; ring
  rw [he, ProbDist.expect_mul_const, ProbDist.expect_add, ProbDist.expect_sub,
    ProbDist.expect_const_mul, h.second, h.mean, ProbDist.expect_const]
  ring

theorem UnitScore.window (h : UnitScore p X K) (hm : 0 < M) (hb : |b| ≤ M) :
    (∫ t in -M..M, scoreRisk p X b t) ∈
      Icc ((1 + b ^ 2) / 2 - 2 / M ^ 2 * K) ((1 + b ^ 2) / 2) := by
  rw [scoreRisk_integral hb, ← h.square]
  constructor
  · rw [sub_le_comm, ← ProbDist.expect_sub]
    refine (p.expect_mono fun y => stepCut_remainder hm hb (X y)).trans ?_
    rw [ProbDist.expect_const_mul]
    exact mul_le_mul_of_nonneg_left h.fourth (by positivity)
  exact p.expect_mono fun y => div_le_div_of_nonneg_right (stepCut_bounds hb _) (by norm_num)

def normScore (Z : A → ℝ) (G : ℝ) (y : A) := Z y / G

theorem QuadraticScore.normalized {G : ℝ} {P : unitInterval → ProbDist A ℝ} {Z : A → ℝ}
    (h : QuadraticScore P Z (G ^ 2) (K * G ^ 2)) (hk : 0 ≤ K) (hg : 1 ≤ G) :
    UnitScore (P 0) (normScore Z G) (K + 3) := by
  have hp : 0 < G := by linarith
  constructor
  · unfold normScore
    simp_rw [div_eq_mul_inv]
    rw [ProbDist.expect_mul_const, h.mean, zero_mul]
  · simp_rw [normScore, div_pow, div_eq_mul_inv]
    rw [ProbDist.expect_mul_const, h.second]
    field_simp
  simp_rw [normScore, div_pow, div_eq_mul_inv]
  rw [ProbDist.expect_mul_const, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact h.score_fourth.trans (by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (show 2 ≤ 4 by decide)) hk])

end Rati.SLT.Switch
