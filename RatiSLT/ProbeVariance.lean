/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeIntervals
import RatiSLT.WeightedScore
import Rati.Learning.TubeMotion

/-! # Predictable changes of the clock of a binary contrast

The plan H determines the data law, G the weight of the centered
sign, and J the clock. All three can depend on the entire prefix.
Squared weights and clock increments must be comparable at each node,
including nodes at which they both vanish.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open Tube LogEpoch
variable {J G : ProbePlan} {C K R a b ε δ : ℝ} {f : ℝ → ℝ} {k : ℕ}

/-- A clock with bounded steps comparable to those of the contrast. -/
structure ContrastClock (G J : ProbePlan) (C : ℝ) : Prop where
  bounded : J.Bounded
  factor : 1 ≤ C
  lower : ∀ n a, |J.pick n a| ≤ |G.pick n a|
  upper : ∀ n a, |G.pick n a| ≤ C * |J.pick n a|

theorem Bounded.self_clock (hb : H.Bounded) : ContrastClock H H 1 :=
  ⟨hb, le_rfl, fun _ _ => le_rfl, fun _ _ => by rw [one_mul]⟩

theorem ContrastClock.time_le (h : ContrastClock G J C)
    (X : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) :
    G.timePath X i ω ≤ C ^ 2 * J.timePath X i ω := by
  induction i with
  | zero =>
    suffices (2 : ℝ) ≤ C ^ 2 * 2 by simpa [timePath, clock, info, strength]
    exact le_mul_of_one_le_left zero_le_two (one_le_pow₀ h.factor)
  | succ n ih =>
    rw [time_succ, time_succ, mul_add]
    refine add_le_add ih ?_
    simpa only [mul_pow, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (h.upper n (history X n ω)) 2

theorem contrast_follow (H : ProbePlan) (u : ℝ) (G : ProbePlan) (a : Row n) (b : Bool) :
    H.contrast u G (n + 1) (follow a b) = H.contrast u G n a +
      G.pick n a * (sign b - tanh (H.pick n a * u)) := by
  rw [contrast, Fin.sum_univ_castSucc, probes_last, probes_last]
  simp only [probes_follow, contrast]
  simp only [follow, Fin.snoc_castSucc, Fin.snoc_last]

theorem choice_split (z : ℝ) :
    choice z true + choice z false = 1 ∧
      choice z true - choice z false = tanh z := by
  constructor
  · rw [← Fintype.sum_bool (choice z).prob, ProbDist.sum_eq_one]
  simpa [ProbDist.expect, Fintype.sum_bool, sign, sub_eq_add_neg] using expect_sign z

theorem choice_lower (hz : |z| ≤ 1) (b : Bool) : curvature / 2 ≤ choice z b := by
  obtain ⟨h₁, h₂⟩ := choice_split z
  have he : sign (!b) - tanh z = -sign b * (2 * choice z b) := by
    cases b <;> norm_num [sign] <;> linarith only [h₁, h₂]
  have hh := innovation_lower hz (!b)
  have hs : |sign b| = 1 := by cases b <;> norm_num [sign]
  rw [he, abs_mul, abs_neg, hs, abs_of_pos (mul_pos zero_lt_two (choice_pos z b))] at hh
  linarith only [hh]

theorem contrast_motion (hz : |z| ≤ 1)
    (ha : |b| ≤ |a|) (hc : |a| ≤ C * |b|) :
    Motion (curvature / 2) (2 * C) (choice z true) (choice z false)
      (a * (sign true - tanh z)) (a * (sign false - tanh z)) b := by
  obtain ⟨h₁, h₂⟩ := choice_split z
  have he (e : Bool) : |a * (sign e - tanh z)| ∈
      Icc (curvature / 2 * |b|) (2 * C * |b|) := by
    have hl : curvature / 2 ≤ |sign e - tanh z| :=
      (half_le_self curvature_pos.le).trans (innovation_lower hz e)
    have hh : |sign e - tanh z| ≤ 2 := by
      have hs : |sign e| = 1 := by cases e <;> norm_num [sign]
      linarith only [abs_sub (sign e) (tanh z), hs, tanh_abs_le_one z]
    rw [abs_mul, mul_comm |a|, mul_assoc 2]
    exact ⟨mul_le_mul hl ha (abs_nonneg _) (abs_nonneg _),
      mul_le_mul hh hc (abs_nonneg _) zero_le_two⟩
  refine ⟨half_pos curvature_pos, choice_lower hz _, choice_lower hz _, h₁, ?_, he _, he _⟩
  norm_num [sign]
  linear_combination a * h₂ - (a * tanh z) * h₁

def motionRate (C K : ℝ) := (2 * K + (2 * C + 1) ^ 2) / (curvature / 2) ^ 2

theorem motionRate_nonneg (hK : 0 ≤ K) (C : ℝ) : 0 ≤ motionRate C K := by
  unfold motionRate
  positivity

theorem motionRate_le (hK : 0 ≤ K) (C : ℝ) :
    2 * K + (2 * C + 1) ^ 2 ≤ (2 * motionRate C K + 4) * (curvature / 2) ^ 2 := by
  have hp := half_pos curvature_pos
  have hh : motionRate C K ≤ 2 * motionRate C K + 4 := by
    linarith only [motionRate_nonneg hK C]
  simpa only [motionRate, div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')] using
    mul_le_mul_of_nonneg_right hh (sq_nonneg (curvature / 2))

theorem ContrastClock.advance (h : ContrastClock G J C) (hb : H.Bounded) (hu : |u| ≤ 1)
    (hf : Curve K f) (ha : 1 ≤ a) (hr : 0 < r) (hs : 4 * (2 * motionRate C K + 4) * a ≤ r)
    (w : Row n) (s t : ℝ) :
    let z := H.pick n w * u
    let V := value f (motionRate C K) a r
    V s t ≤ choice z true * V (s + G.pick n w * (sign true - tanh z)) (t + J.pick n w ^ 2) +
      choice z false * V (s + G.pick n w * (sign false - tanh z)) (t + J.pick n w ^ 2) := by
  have hz : |H.pick n w * u| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hb n w)
  exact (contrast_motion hz (h.lower n w) (h.upper n w)).advance hf ha hr
    (motionRate_nonneg hf.nonneg C) (motionRate_le hf.nonneg C) hs (h.bounded n w) s t

end Rati.SLT.DiscountProbe.ProbePlan
