/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TiltRule
import RatiSLT.LocalContiguity

/-! # Confidence and resolution for a finite experiment

A likelihood second moment transfers small errors to nearby
states. A normalized tilt supplies one deterministic test with
exponentially small errors away from that neighborhood. The
parameter u is the negative logarithm of the tolerated miss rate.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SampleConversion.Rare

variable {W A : Type*} [MeasurableSpace W] [Fintype A]
    {P : LawFamily W A} {x : W} {K : W → ℝ}
    {u r b : ℝ} {f : A → ℝ}

theorem Tilt.confidence (h : Tilt P x K (u * r) (exp (b * u)) f) (hu : 1 ≤ u) :
    1 - P.uptake (tiltRule f (exp (-((b + 1) * u)))) x ≤ exp (-u) ∧
    ∀ w, P.uptake (tiltRule f (exp (-((b + 1) * u)))) w ≤
      exp (b + 1) * exp (-(r * K w)) := by
  have ha := exp_pos (-((b + 1) * u))
  constructor
  · have hs := h.reliable ha.le
    rw [← exp_add, show -((b + 1) * u) + b * u = -u by ring] at hs
    linarith only [hs]
  intro w
  rw [← exp_add]
  rcases le_total 0 (b + 1 + -(r * K w)) with hk|hk
  · exact (P.uptake_mem _ _).2.trans (Real.one_le_exp_iff.mpr hk)
  refine (h.rare ha w).trans ?_
  rw [← exp_sub, exp_le_exp]
  linarith only [mul_le_mul_of_nonpos_right hu hk]

theorem uptake_of_confidence (hp : ∀ y, 0 < P.law x y) (d : A → ProbDist Bool ℝ)
    (hu : 4 ≤ exp (u / 2)) (hd : 1 - P.uptake d x ≤ exp (-u))
    {w : W} (hm : secondMoment (P.law w) (P.law x) ≤ exp (u / 2)) :
    1 / 2 ≤ P.uptake d w := by
  let g y := 1 - d y true
  have hg (y) : g y ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr ((d y).le_one true), sub_le_self _ ((d y).nonneg true)⟩
  have he (v) : (P.law v).expect g = 1 - P.uptake d v := by
    rw [uptake, ← (P.law v).expect_const 1, ← ProbDist.expect_sub]
  have h := test_secondMoment (P.law w) (P.law x) hp g hg (2 * exp (u / 2))
  rw [he w, he x] at h
  have ht := mul_le_mul_of_nonneg_left hd (sq_nonneg (2 * exp (u / 2)))
  have he' : (2 * exp (u / 2)) ^ 2 * exp (-u) = 4 := by
    rw [mul_pow, sq (exp _), ← exp_add, mul_assoc, ← exp_add,
      show u / 2 + u / 2 + -u = 0 by ring, Real.exp_zero]
    norm_num
  rw [he'] at ht
  apply (mul_le_mul_iff_right₀ (exp_pos (u / 2))).mp
  linarith only [h, ht, hu, hm]

end Rati.SLT.LawFamily
