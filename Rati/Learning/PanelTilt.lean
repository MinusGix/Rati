/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelEstimator
import Rati.Learning.MeanTail

/-! # Exponential moments of a score on a panel

Bound the log moment generating function in terms of the expected
counts. The outcomes inside one record may be dependent.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
    {s : (Σ i, Y i) → ℝ} {t : ℝ}

private theorem tilt {A : Type*} [Fintype A] (q : ProbDist A ℝ) (z : A → ℝ)
    (h : ∀ j, |t * z j| ≤ 1) (m : ℕ) :
    (q.iid m).expect (fun w => ∏ j, exp (t * z (w j))) ≤
      exp (m * (t * q.expect z + t ^ 2 * q.expect (fun a => z a ^ 2))) := by
  have hm := q.moment (fun a => t * z a) zero_le_one
    (by simpa only [one_mul] using h) le_rfl le_rfl
  simp only [one_mul, one_pow, mul_pow, ProbDist.expect_const_mul] at hm
  rw [exp_nat_mul, ProbDist.iid_factor q m (fun _ a => exp (t * z a)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀
    (Finset.sum_nonneg fun a _ => mul_nonneg (q.nonneg a) (exp_pos _).le) hm _

variable [DecidableEq I]

theorem total_tilt (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x : W)
    (hs : ∀ j, s j ∈ Icc (-1 : ℝ) 1) (ht : |t| ≤ 1) :
    (joint N p x).expect (fun w => exp (t * total N s w)) ≤
      exp (t * linear s (counts N p x) + t ^ 2 * quadratic s (counts N p x)) := by
  have hl : t * linear s (counts N p x) + t ^ 2 * quadratic s (counts N p x) =
      ∑ i, (N i : ℝ) * (t * (p i x).expect (fun a => s ⟨i, a⟩) +
        t ^ 2 * (p i x).expect (fun a => s ⟨i, a⟩ ^ 2)) := by
    simp only [linear, quadratic, Fintype.sum_sigma, counts, ProbDist.expect,
      Finset.mul_sum, mul_add, Finset.sum_add_distrib, mul_assoc, mul_left_comm t,
      mul_left_comm (t ^ 2)]
  rw [hl, exp_sum]
  simp only [joint, total, Finset.mul_sum, exp_sum]
  rw [ProbDist.expect_pi_prod (fun i => (p i x).iid (N i)) (fun i w => ∏ j, exp (t * s ⟨i, w j⟩))]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ =>
    tilt (p i x) (fun a => s ⟨i, a⟩) (fun a => ?_) _
  · exact Finset.sum_nonneg fun w _ => mul_nonneg (ProbDist.nonneg _ _)
      (Finset.prod_nonneg fun _ _ => (exp_pos _).le)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (abs_le.mpr (hs _))

end Rati.Learning.Experiments.Panels
