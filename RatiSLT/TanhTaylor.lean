/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchKernel

/-! # Taylor coefficients of powers of the Boltzmann mean

At every positive order, at least one of tanh and its square has a
nonzero Taylor coefficient. This matters for testing two candidate
populations from very short records.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

def linkDeriv (j k : ℕ) := iteratedDeriv k (fun z => tanh z ^ j) 0

theorem linkDeriv_step (j k : ℕ) :
    linkDeriv (j + 1) (k + 1) =
      ((j + 1 : ℕ) : ℝ) * (linkDeriv j k - linkDeriv (j + 2) k) := by
  let f (n : ℕ) := fun z => tanh z ^ n
  have hf (n : ℕ) : ContDiffAt ℝ k (f n) 0 := ((link_analytic 0).pow n).contDiffAt
  have he : deriv (f (j + 1)) =
      fun z => ((j + 1 : ℕ) : ℝ) * ((f j - f (j + 2)) z) := by
    funext z
    rw [show deriv (f (j+1)) z = _ from ((deriv_tanh z).fun_pow (j+1)).deriv,
      ← tanh_sech, Nat.add_sub_cancel, Pi.sub_apply]
    unfold f
    rw [pow_add]
    ring
  change iteratedDeriv (k + 1) (f (j + 1)) 0 = _
  rw [iteratedDeriv_succ', he, iteratedDeriv_const_mul (f := f j - f (j+2))
    _ ((hf j).sub (hf _)), iteratedDeriv_sub (hf j) (hf (j+2))]
  rfl

theorem linkDeriv_below (h : k < j) : linkDeriv j k = 0 := by
  induction k generalizing j with
  | zero => simp [linkDeriv, iteratedDeriv_zero, zero_pow (Nat.ne_of_gt h)]
  | succ k ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [linkDeriv_step, ih (by omega), ih (by omega), sub_zero, mul_zero]

theorem linkDeriv_diag (j : ℕ) : 0 < linkDeriv j j := by
  induction j with
  | zero => simp [linkDeriv]
  | succ j ih =>
    rw [linkDeriv_step, linkDeriv_below (by omega : j < j+2), sub_zero]
    exact mul_pos (by positivity) ih

/-- All coefficients with the correct parity are nonzero and
alternate in sign as the derivative order increases by two. -/
theorem linkDeriv_sign (r j : ℕ) :
    0 < (-1 : ℝ) ^ r * linkDeriv (j+1) (j+1 + 2*r) := by
  induction r generalizing j with
  | zero => simpa using linkDeriv_diag (j+1)
  | succ r ih =>
    induction j with
    | zero =>
      rw [show 0+1+2*(r+1) = 2*(r+1)+1 by omega, linkDeriv_step]
      have h : linkDeriv 0 (2*(r+1)) = 0 := by
        simp [linkDeriv, iteratedDeriv_const]
      rw [h, zero_sub, Nat.cast_one, one_mul, pow_succ, mul_neg_one, neg_mul_neg,
        show 2*(r+1) = 1+1+2*r by omega]
      exact ih 1
    | succ j hj =>
      rw [show j+1+1+2*(r+1) = j+1+2*(r+1)+1 by omega, linkDeriv_step,
        mul_left_comm, mul_sub]
      apply mul_pos (by positivity)
      apply sub_pos.mpr
      refine lt_trans ?_ hj
      rw [pow_succ, mul_neg_one, neg_mul, neg_neg_iff_pos,
        show j+1+2*(r+1) = j+2+1+2*r by omega]
      exact ih (j+2)

/-- The first or second moment of the observable mean contains
a nonzero coefficient at each order k. -/
theorem short_link_derivative (hk : 0 < k) :
    ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ linkDeriv j k ≠ 0 := by
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine ⟨2, by decide, le_rfl, ?_⟩
    rw [show k = 1+1+2*(r-1) by omega]
    exact right_ne_zero_of_mul (linkDeriv_sign (r-1) 1).ne'
  · refine ⟨1, le_rfl, by decide, ?_⟩
    rw [show k = 0+1+2*r by omega]
    exact right_ne_zero_of_mul (linkDeriv_sign r 0).ne'

theorem short_link_coefficient (hk : 0 < k) :
    ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ ∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesAt (fun z => tanh z ^ j) p 0 ∧ p.coeff k ≠ 0 := by
  obtain ⟨j, hj, hj', he⟩ := short_link_derivative hk
  have ha : AnalyticAt ℝ (fun z => tanh z ^ j) 0 := (link_analytic 0).pow j
  obtain ⟨p, r, hp⟩ := ha
  refine ⟨j, hj, hj', p, ⟨r, hp⟩, fun h => he ?_⟩
  rw [linkDeriv, iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul]
  change k.factorial • p.coeff k = 0
  rw [h, smul_zero]

end Rati.SLT.DiscountProbe.FreshPanel
