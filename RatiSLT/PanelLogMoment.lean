/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelLogRatio

/-! # Exponential bounds on a panel log likelihood

Under any data law v, a per-record log moment bound adds over
the design with the multiplicity of each panel.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y z : W}
    [DecidableEq I] {v : W} {θ : ℝ}

theorem joint_log_moment (N : I → ℕ) (hx : ∀ i a, 0 < p i x a)
    (hz : ∀ i a, 0 < p i z a) (b : I → ℝ)
    (h : ∀ i, (p i v).expect (fun a =>
      exp (-(θ * logRatio (p i x) (p i z) a))) ≤ exp (b i)) :
    (joint N p v).expect (fun w => exp (-(θ * logRatio (joint N p x) (joint N p z) w))) ≤
      exp (∑ i, (N i : ℝ) * b i) := by
  let f (i : I) (a : Y i) := exp (-(θ * logRatio (p i x) (p i z) a))
  rw [joint_log N hx hz, exp_sum]
  simp only [joint, total, Finset.mul_sum, ← Finset.sum_neg_distrib, exp_sum]
  erw [ProbDist.expect_pi_prod (fun i => (p i v).iid (N i)) (fun i w => ∏ j, f i (w j))]
  have hn (i : I) (a : Y i) : 0 < f i a := exp_pos _
  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun w _ =>
    mul_nonneg (ProbDist.nonneg _ _) (Finset.prod_nonneg fun _ _ => (hn _ _).le)) ?_
  intro i _
  rw [ProbDist.iid_factor _ _ (fun _ => f i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, exp_nat_mul]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun a _ =>
    mul_nonneg ((p i v).nonneg _) (hn _ _).le) (h i) _

end Rati.SLT.Switch
