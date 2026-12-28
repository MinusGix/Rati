/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Feedback
import RatiSLT.ProbeCalculus
import RatiSLT.ScoreTails

/-!
# Discount probes with feedback

A record contains the actions and reveals the probes that were used.
Its probability is the product likelihood times a signal-independent
factor. This covers feedback, recorded randomization and stopping with
zero probes for the unused positions. The factorization alone suffices
for the likelihood, score and KL identities below.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning MeasureTheory Finset

/-- A finite recorded experiment. The signal ranges over the whole real
line so exponential tilts and derivatives can use the normalized law. -/
structure Protocol (n : ℕ) (A : Type*) [Fintype A] where
  law : Channel ℝ A ℝ
  design : A → Fin n → ℝ
  actions : A → Fin n → Bool
  weight : A → ℝ
  factor : ∀ u a, law u a = weight a * likelihood (design a) (actions a) u

namespace Protocol
variable {n : ℕ} {A : Type*} [Fintype A]

/-- Feedback without auxiliary randomness. -/
def feedback (plan : FeedbackPlan n Bool ℝ) : Protocol n (Fin n → Bool) where
  law := plan.channel fun d => ⟨fun u => choice (d * u)⟩
  design := plan.select
  actions := id
  weight := fun _ => 1
  factor _ _ := (one_mul _).symm

/-- A random seed is sampled independently of the signal and included
in the record. The seed may specify the entire future random tape. -/
def randomized (π : ProbDist A ℝ) (plan : A → FeedbackPlan n Bool ℝ) :
    Protocol n (A × (Fin n → Bool)) where
  law := adaptiveChannel ⟨fun _ => π⟩ fun a => (feedback (plan a)).law
  design x := (plan x.1).select x.2
  actions := Prod.snd
  weight x := π x.1
  factor _ _ := rfl

theorem feedback_fixed (d : Fin n → ℝ) :
    (feedback (FeedbackPlan.fixed d)).law = probeChannel d := rfl

variable (P : Protocol n A)

/-- Total squared mismatch along the realized record. -/
def strength (x : A) := DiscountProbe.strength (P.design x)

theorem strength_nonneg (x : A) : 0 ≤ P.strength x :=
  DiscountProbe.strength_nonneg _

def score (u : ℝ) (x : A) := DiscountProbe.score (P.design x) u (P.actions x)

def Bounded : Prop := ∀ x i, |P.design x i| ≤ 1

variable {W : Type*} [MeasurableSpace W]

/-- Conditional cost given the record. Off the support we use the same
formula, which has no effect on any probability or expectation. -/
def cost (μ : Measure W) (S : Set W) (g f : W → ℝ) (x : A) :=
  designCost μ S g f (P.design x) (P.actions x)

/-- The ordinary posterior for the full record agrees with the posterior
computed from the chosen multipliers and actions, even under feedback. -/
theorem posterior_eq (μ : Measure W) (S : Set W) (g f : W → ℝ) {x : A} {u : ℝ}
    (hx : P.law u x ≠ 0) :
    posteriorMean μ S g (fun w => P.law (f w) x) = P.cost μ S g f x := by
  have hn : P.weight x ≠ 0 := by
    rw [P.factor] at hx
    exact left_ne_zero_of_mul hx
  simp_rw [P.factor]
  exact posteriorMean_scale hn

theorem reweight (u v : ℝ) (x : A) :
    P.law v x = P.law u x *
      Real.exp (P.score u x * (v - u) - divergence (P.design x) u v) := by
  have he := (div_eq_iff (likelihood_pos _ _ u).ne').mp
    (likelihood_ratio (P.design x) (P.actions x) u v)
  rw [P.factor, P.factor, he, score, mul_assoc, mul_comm (likelihood _ _ u)]

theorem absCont (u v : ℝ) : AbsCont (P.law u) (P.law v) := by
  intro x hx
  rw [P.reweight u v]
  exact mul_ne_zero hx (Real.exp_pos _).ne'

theorem score_mean (u : ℝ) : (P.law u).expect (P.score u) = 0 := by
  have hd (x : A) : HasDerivAt (fun v => P.law v x) (P.law u x * P.score u x) u := by
    simp_rw [P.factor, score, mul_assoc]
    exact (hasDerivAt_likelihood (P.design x) (P.actions x) u).const_mul (P.weight x)
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hd x)
  simp_rw [fun v => (P.law v).sum_eq_one] at he
  exact he.unique (hasDerivAt_const _ _)

/-- Adaptive KL chain rule. The expectation uses the first signal's
distribution of probe paths. -/
theorem kl_eq (u v : ℝ) :
    klDiv (P.law u) (P.law v) =
      (P.law u).expect (fun x => divergence (P.design x) u v) := by
  have he : klDiv (P.law u) (P.law v) =
      (P.law u).expect (fun x => divergence (P.design x) u v - P.score u x * (v - u)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P.law u x = 0
    · rw [hx, zero_mul, zero_mul]
    rw [P.reweight u v, ← div_div, div_self hx, one_div, Real.log_inv, Real.log_exp,
      neg_sub]
  rw [he, ProbDist.expect_sub, ProbDist.expect_mul_const, P.score_mean, zero_mul, sub_zero]

theorem kl_upper (u v : ℝ) :
    klDiv (P.law u) (P.law v) ≤ (P.law u).expect P.strength * (v - u) ^ 2 / 2 := by
  rw [P.kl_eq]
  have he := (P.law u).expect_mono fun x => divergence_upper (P.design x) u v
  simp only [div_eq_mul_inv, ProbDist.expect_mul_const] at he ⊢
  exact he

/-- A sub-Gaussian bound using the actual, random strength. -/
theorem exponential_bound (u θ : ℝ) :
    (P.law u).expect (fun x => Real.exp (θ * P.score u x - P.strength x * θ ^ 2 / 2)) ≤ 1 := by
  rw [← (P.law (u + θ)).sum_eq_one]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only
  rw [P.reweight u (u + θ), add_sub_cancel_left, mul_comm θ]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_left ?_ _))
    ((P.law u).nonneg x)
  simpa only [add_sub_cancel_left, strength] using divergence_upper (P.design x) u (u + θ)

/-- A concentration bound valid without a deterministic information
budget. The factor in the square root pays for random strength. -/
theorem score_mixture (u : ℝ) {r : ℝ} (hr : 0 < r) :
    (P.law u).expect (fun x => Real.exp (P.score u x ^ 2 / (2 * (P.strength x + r))) *
      Real.sqrt (r / (P.strength x + r))) ≤ 1 :=
  gaussian_mixture _ _ _ P.strength_nonneg (P.exponential_bound u) hr

end Protocol
end Rati.SLT.DiscountProbe
