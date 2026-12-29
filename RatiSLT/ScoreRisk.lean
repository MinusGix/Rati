/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreStep

/-! # Integrating a random threshold

Only finitely many noise values occur, with arbitrary masses.
In particular, no continuity or symmetry of the noise law is assumed.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {p : ProbDist A ℝ} {X : A → ℝ}
    {M b x t u a d K : ℝ}

def scoreCDF (p : ProbDist A ℝ) (X : A → ℝ) (t : ℝ) :=
  p.expect (fun y => scoreStep (X y) t)

def scoreRisk (p : ProbDist A ℝ) (X : A → ℝ) (b t : ℝ) :=
  hingeLoss b t (scoreCDF p X t)

theorem scoreCDF_mem (p : ProbDist A ℝ) (X : A → ℝ) (t : ℝ) :
    scoreCDF p X t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact (p.expect_const 0).symm.le.trans (p.expect_mono fun y => (scoreStep_mem (X y) t).1)
  exact (p.expect_mono fun y => (scoreStep_mem (X y) t).2).trans_eq (p.expect_const 1)

theorem scoreCDF_mono (p : ProbDist A ℝ) (X : A → ℝ) : Monotone (scoreCDF p X) :=
  fun _ _ h => p.expect_mono fun y => scoreStep_mono (X y) h

theorem scoreRisk_integrable (p : ProbDist A ℝ) (X : A → ℝ) (b a u : ℝ) :
    IntervalIntegrable (scoreRisk p X b) volume a u :=
  hinge_integrable (scoreCDF_mono p X) b a u

theorem scoreRisk_integral (hb : |b| ≤ M) (p : ProbDist A ℝ) (X : A → ℝ) :
    (∫ t in -M..M, scoreRisk p X b t) =
      p.expect (fun y => (stepCut M (X y) + b) ^ 2 / 2) := by
  have he : scoreRisk p X b = fun t => p.expect fun y => hingeLoss b t (scoreStep (X y) t) := by
    funext t
    rw [scoreRisk, scoreCDF, hingeLoss, ← ProbDist.expect_const_mul, ← p.expect_const (max _ _),
      ← ProbDist.expect_sub]
    rfl
  rw [he]
  unfold ProbDist.expect
  rw [intervalIntegral.integral_finsetSum
    (f := fun y t => p y * hingeLoss b t (scoreStep (X y) t))
    (fun y _ => (hinge_integrable (scoreStep_mono (X y)) b _ _).const_mul _)]
  simp_rw [intervalIntegral.integral_const_mul, hinge_integral hb]

theorem stepCut_bounds (hb : |b| ≤ M) (x : ℝ) :
    (stepCut M x + b) ^ 2 ≤ (b - x) ^ 2 := by
  rcases le_total |x| M with hx|hx
  · rw [stepCut_eq hx]
    exact le_of_eq (by ring)
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  unfold stepCut
  rcases le_total (-M) (-x) with h|h
  · rw [max_eq_right h]
    rcases le_total M (-x) with h'|h'
    · rw [min_eq_left h']
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [min_eq_right h']
    exact le_of_eq (by ring)
  rw [max_eq_left h, min_eq_right (by linarith)]
  rw [← neg_sq (-M + b), ← neg_sq (b - x)]
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem stepCut_remainder (hm : 0 < M) (hb : |b| ≤ M) (x : ℝ) :
    (b - x) ^ 2 / 2 - (stepCut M x + b) ^ 2 / 2 ≤ 2 / M ^ 2 * x ^ 4 := by
  rcases le_total |x| M with hx|hx
  · rw [stepCut_eq hx, show -x + b = b - x by ring, sub_self]
    positivity
  have he := sq_le_sq.mpr ((abs_sub b x).trans
    (show |b| + |x| ≤ |2 * x| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith))
  have hj := sq_le_sq.mpr (show |M| ≤ |x| by rwa [abs_of_pos hm])
  calc
    _ ≤ 2 * x ^ 2 := by nlinarith only [he, sq_nonneg (stepCut M x + b)]
    _ ≤ _ := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg x)]

end Rati.SLT.Switch
