/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureMoment

/-! # Log likelihood and relative entropy of a retained panel

Any number of people may be sampled at each of finitely many
design points. An observation from one person is treated as
a single record with its own finite alphabet.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y z : W}

def panelInfo (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :=
  ∑ i, (N i : ℝ) * (p i x).referenceDistance (p i x) (p i y)

def logScore (p : ∀ i, W → ProbDist (Y i) ℝ) (x z : W) (j : Σ i, Y i) :=
  logRatio (p j.1 x) (p j.1 z) j.2

variable [DecidableEq I]

theorem joint_log (N : I → ℕ) (hx : ∀ i a, 0 < p i x a) (hz : ∀ i a, 0 < p i z a) :
    logRatio (joint N p x) (joint N p z) = total N (logScore p x z) := by
  funext w
  simp only [logRatio, joint, ProbDist.pi_apply, ProbDist.iid_apply, ← Finset.prod_div_distrib]
  rw [Real.log_prod (fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ =>
    (div_pos (hz i (w i j)) (hx i (w i j))).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Real.log_prod (fun j _ => (div_pos (hz i (w i j)) (hx i (w i j))).ne')

theorem joint_kl (N : I → ℕ) (hx : ∀ i a, 0 < p i x a) (hz : ∀ i a, 0 < p i z a) :
    klDiv (joint N p z) (joint N p x) = ∑ i, (N i : ℝ) * klDiv (p i z) (p i x) := by
  change (joint N p z).expect (logRatio _ _) = _
  rw [joint_log N hx hz, total_mean, linear, Fintype.sum_sigma]
  simp only [counts, logScore, logRatio, klDiv, Finset.mul_sum, mul_assoc]

theorem joint_log_variance (N : I → ℕ) (hx : ∀ i a, 0 < p i x a)
    (hz : ∀ i a, 0 < p i z a) :
    (joint N p z).expect (fun w => (logRatio (joint N p x) (joint N p z) w -
      klDiv (joint N p z) (joint N p x)) ^ 2) ≤
      ∑ i, (N i : ℝ) * (p i z).expect (fun a => logRatio (p i x) (p i z) a ^ 2) := by
  change (joint N p z).expect (fun w => (logRatio _ _ w -
    (joint N p z).expect (logRatio _ _)) ^ 2) ≤ _
  rw [joint_log N hx hz]
  refine (total_variance N p z _).trans_eq ?_
  simp only [quadratic, Fintype.sum_sigma, counts, logScore, ProbDist.expect, Finset.mul_sum,
    mul_assoc]

end Rati.SLT.Switch
