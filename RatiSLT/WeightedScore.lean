/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveContrast

/-! # A self-normalized bound for predictable transforms

The binary score has two possible increments. On the bounded
parameter region both magnitudes dominate the probe magnitude
times the same positive constant. This lets the realized sum of
squared increments serve as a clock even for nonzero signals.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Real
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H G : ProbePlan}
  {u v c b θ : ℝ} {n i k : ℕ} {ω : Ω}
variable {B : Weight}
open Finset

theorem innovation_lower (hu : |u| ≤ 1) (a : Bool) :
    curvature ≤ |sign a - tanh u| := by
  have hl : 2 * curvature ≤ 1 - tanh u ^ 2 := by
    have hc := Real.cosh_le_cosh.mpr (show |u| ≤ |(1 : ℝ)| by simpa using hu)
    rw [tanh_sech, curvature, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact inv_anti₀ (pow_pos (cosh_pos _) _) (pow_le_pow_left₀ (cosh_pos _).le hc 2)
  have hh : |sign a + tanh u| ≤ 2 := by
    have he : |sign a| = 1 := by cases a <;> simp [sign]
    exact (abs_add_le _ _).trans (by linarith only [he, tanh_abs_le_one u])
  have he : 1 - tanh u ^ 2 = (sign a - tanh u) * (sign a + tanh u) := by
    rw [mul_comm, ← sq_sub_sq, sign_sq]
  rw [he] at hl
  apply (mul_le_mul_iff_left₀ zero_lt_two).mp
  rw [mul_comm curvature]
  exact (hl.trans (le_abs_self _)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _))

theorem scoreTerm_lower (hu : |u| ≤ 1) (hv : |v| ≤ 1) (a : Bool) :
    curvature * |v| ≤ |scoreTerm v u a| := by
  have hh : |v * u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans hv
  rw [scoreTerm, abs_mul, mul_comm curvature]
  exact mul_le_mul_of_nonneg_left (innovation_lower hh _) (abs_nonneg _)

def weightedIncrement (H : ProbePlan) (u : ℝ) (B : Weight) (X : ℕ → Ω → Bool)
    (ω : Ω) (i : ℕ) :=
  B i (history X i ω) * scoreTerm (H.pick i (history X i ω)) u (X i ω)

def weightedScore (H : ProbePlan) (u : ℝ) (B : Weight) (X : ℕ → Ω → Bool)
    (n : ℕ) (ω : Ω) := ∑ i ∈ range n, H.weightedIncrement u B X ω i

def squareClock (H : ProbePlan) (u : ℝ) (B : Weight) (X : ℕ → Ω → Bool)
    (n : ℕ) (ω : Ω) := 2 + ∑ i ∈ range n, H.weightedIncrement u B X ω i ^ 2

def weightedPlan (H : ProbePlan) (B : Weight) : ProbePlan where
  pick i a := curvature * B i a * H.pick i a

theorem squareClock_ge (H : ProbePlan) (u : ℝ) (B : Weight) (X : ℕ → Ω → Bool)
    (n : ℕ) (ω : Ω) : 2 ≤ H.squareClock u B X n ω :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem squareClock_succ (H : ProbePlan) (u : ℝ) (B : Weight) (X : ℕ → Ω → Bool)
    (n : ℕ) (ω : Ω) :
    H.squareClock u B X (n + 1) ω =
      H.squareClock u B X n ω + H.weightedIncrement u B X ω n ^ 2 := by
  rw [squareClock, squareClock, sum_range_succ, add_assoc]

theorem weighted_contrast (H : ProbePlan) (u : ℝ) (B : Weight) (X : ℕ → Ω → Bool)
    (n : ℕ) (ω : Ω) :
    H.contrastPath u (H.weightedPlan B) X n ω = curvature * H.weightedScore u B X n ω := by
  rw [contrast_eq, weightedScore, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [weightedPlan, weightedIncrement, scoreTerm, mul_assoc]

theorem Bounded.weighted_clock (hb : H.Bounded) (hu : |u| ≤ 1) (B : Weight)
    (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    (H.weightedPlan B).timePath X n ω ≤ H.squareClock u B X n ω := by
  induction n with
  | zero => simp [timePath, clock, info, strength, squareClock]
  | succ n ih =>
    rw [time_succ, squareClock_succ]
    refine add_le_add ih ?_
    apply sq_le_sq.mpr
    rw [weightedIncrement]
    simp only [weightedPlan, abs_mul, abs_of_pos curvature_pos, mul_assoc]
    rw [mul_left_comm curvature]
    exact mul_le_mul_of_nonneg_left (scoreTerm_lower hu (hb _ _) _) (abs_nonneg _)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.weighted_bound (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1)
    (B : Weight) :
    HasLineBound P (fun n ω => curvature * H.weightedScore u B X n ω)
      (H.squareClock u B X) := by
  intro θ b
  refine le_trans (measureReal_mono ?_) (hx.contrast_bound (H.weightedPlan B) θ b)
  rintro ω ⟨n, hn⟩
  refine ⟨n, ?_⟩
  rw [weighted_contrast]
  exact le_trans hn (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hb.weighted_clock hu _ _ _ _) (sq_nonneg θ)) zero_le_two) _)

end Rati.SLT.DiscountProbe.ProbePlan
