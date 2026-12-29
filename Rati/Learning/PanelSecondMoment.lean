/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RareOverlap
import Rati.Learning.PanelDistance
import Rati.Learning.AffinityBound

/-! # Likelihood second moments of independent panels

Under full support the second moment is one plus Pearson's
chi-squared divergence. Independent panels turn upper bounds
on that divergence into additive bounds on log moments.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.Rare
open Real ProbDist Experiments.Panels

variable {A I W : Type*} [Fintype A] [Fintype I] [DecidableEq I]
    {Y : I → Type*} [∀ i, Fintype (Y i)]

theorem secondMoment_reference (P Q : ProbDist A ℝ) (hq : ∀ i, 0 < Q i) :
    secondMoment P Q = 1 + Q.referenceDistance Q P := by
  have he (i) : (Q i - P i) ^ 2 / Q i = Q i - 2 * P i + P i ^ 2 / Q i := by
    have hi := hq i
    field_simp
    ring
  simp only [secondMoment, referenceDistance, he, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, P.sum_eq_one, Q.sum_eq_one]
  ring

theorem secondMoment_pi (P Q : ∀ i, ProbDist (Y i) ℝ) :
    secondMoment (ProbDist.pi P) (ProbDist.pi Q) = ∏ i, secondMoment (P i) (Q i) := by
  unfold secondMoment
  rw [Fintype.prod_sum (fun i => fun a => P i a ^ 2 / Q i a)]
  simp only [pi_apply, Finset.prod_div_distrib, Finset.prod_pow]

theorem secondMoment_joint (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :
    secondMoment (joint N p x) (joint N p y) =
      ∏ i, secondMoment (p i x) (p i y) ^ N i := by
  simp only [joint, secondMoment_pi, secondMoment_iid]

theorem secondMoment_joint_le (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ)
    (x y : W) (b : I → ℝ) (hp : ∀ i a, 0 < p i y a)
    (hb : ∀ i, (p i y).referenceDistance (p i y) (p i x) ≤ b i) :
    secondMoment (joint N p x) (joint N p y) ≤ exp (∑ i, N i * b i) := by
  rw [secondMoment_joint, exp_sum]
  have hn (i) : 0 ≤ secondMoment (p i x) (p i y) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) ((p i y).nonneg _)
  refine Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hn i) _) ?_
  intro i _
  rw [exp_nat_mul]
  refine pow_le_pow_left₀ (hn i) ?_ _
  rw [secondMoment_reference _ _ (hp i), add_comm]
  exact (add_le_add_left (hb i) _).trans (add_one_le_exp _)

end Rati.Learning.SampleConversion.Rare
