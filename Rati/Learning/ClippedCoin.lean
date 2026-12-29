/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ClipUnit
import Rati.Learning.MeanTail
import Rati.Learning.SampleVariance
import Rati.Learning.Simulation

/-!
# Simulating a coin from a real-valued unbiased score

A score with the right mean can leave the unit interval.
Clipping the sample average changes its expectation only through
the two overshoots, each bounded by an exponential moment.
-/

noncomputable section
namespace Rati.Learning.ClippedCoin
open Real Set ProbDist

variable {Y : Type*} [Fintype Y] {N : ℕ} {t b : ℝ}

/-- The expected positive part, with the reciprocal sample size
factor retained. -/
theorem excess (p : ProbDist Y ℝ) (f : Y → ℝ) (hn : 0 < N) (ht : 0 < t)
    (he : p.expect (fun y => exp (t * f y)) ≤ exp (-b)) :
    (p.iid N).expect (fun w => max 0 (sampleAverage f w)) ≤
      exp (N * (-b)) / (N * t) := by
  rw [le_div_iff₀ (by positivity), ← expect_mul_const, exp_nat_mul]
  let g := fun y => exp (t * f y)
  have h := p.iid_factor N (fun _ => g)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hp : 0 ≤ p.expect g := (p.expect_const 0).symm.le.trans
    (p.expect_mono fun y => (exp_pos _).le)
  refine le_trans ?_ (h.trans_le (pow_le_pow_left₀ hp he N))
  apply expect_mono
  intro w
  simp only [g, ← exp_sum, ← Finset.mul_sum]
  rcases le_total (sampleAverage f w) 0 with hl|hl
  · rw [max_eq_left hl, zero_mul]
    exact (exp_pos _).le
  rw [max_eq_right hl, sampleAverage,
    show (N : ℝ)⁻¹ * (∑ i, f (w i)) * (N*t) = t * (∑ i, f (w i)) by field_simp]
  exact (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)

omit [Fintype Y] in
theorem average_neg (f : Y → ℝ) (w : Fin N → Y) :
    -sampleAverage f w = sampleAverage (fun y => -f y) w := by
  simp [sampleAverage]

omit [Fintype Y] in
theorem average_offset (f : Y → ℝ) (w : Fin N → Y) (hn : 0 < N) :
    sampleAverage f w - 1 = sampleAverage (fun y => f y - 1) w := by
  simp [sampleAverage, Finset.sum_sub_distrib, mul_sub, hn.ne']

theorem bias (p : ProbDist Y ℝ) (f : Y → ℝ) (hn : 0 < N) (ht : 0 < t)
    (hl : p.expect (fun y => exp (t * (-f y))) ≤ exp (-b))
    (hu : p.expect (fun y => exp (t * (f y - 1))) ≤ exp (-b)) :
    |p.expect f - (p.iid N).expect (fun w => clipUnit (sampleAverage f w))| ≤
      exp (N * (-b)) / (N * t) := by
  rw [abs_sub_le_iff, ← p.expect_sampleAverage f hn, ← expect_sub, ← expect_sub]
  constructor
  · refine le_trans ((p.iid N).expect_mono fun w => clipUnit_below _) ?_
    simp_rw [average_offset f _ hn]
    exact excess p _ hn ht hu
  refine le_trans ((p.iid N).expect_mono fun w => clipUnit_above _) ?_
  simp_rw [average_neg]
  exact excess p _ hn ht hl

def toss (f : Y → ℝ) (N : ℕ) : Channel (Fin N → Y) Bool ℝ where
  kernel w :=
    let x := clipUnit_mem (sampleAverage f w)
    ProbDist.mix _ x.1 x.2 (ProbDist.dirac false) (ProbDist.dirac true)

omit [Fintype Y] in
theorem heads (f : Y → ℝ) (w : Fin N → Y) :
    toss f N w true = clipUnit (sampleAverage f w) := by
  simp [toss]

theorem tv_bool (p q : ProbDist Bool ℝ) : tvDist p q = |p true - q true| := by
  have hp := p.sum_eq_one
  have hq := q.sum_eq_one
  rw [Fintype.sum_bool] at hp hq
  rw [tvDist, Fintype.sum_bool, show p false - q false = q true - p true by linarith,
    abs_sub_comm (q true)]
  ring

variable {Θ : Type*}

/-- One fixed simulator, shared by all parameters. -/
theorem simulation (K : Channel Θ Y ℝ) (L : Channel Θ Bool ℝ)
    (f : Y → ℝ) (hn : 0 < N) (ht : 0 < t)
    (he : ∀ x, (K x).expect f = L x true)
    (hl : ∀ x, (K x).expect (fun y => exp (t * (-f y))) ≤ exp (-b))
    (hu : ∀ x, (K x).expect (fun y => exp (t * (f y - 1))) ≤ exp (-b)) :
    (K.iid N).Simulates L (exp (N * (-b)) / (N * t)) := by
  refine ⟨toss f N, fun x => ?_⟩
  rw [tv_bool, ← he, Channel.comp_apply]
  simp_rw [heads]
  exact bias (K x) f hn ht (hl x) (hu x)

end Rati.Learning.ClippedCoin
