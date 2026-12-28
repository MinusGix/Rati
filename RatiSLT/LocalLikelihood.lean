/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LikelihoodTaylor
import RatiSLT.IID

/-! # Uniform local likelihood moments on a finite alphabet

The relative variance bound makes the log ratio small pointwise
on the data support when its mean is small. Use the normalization
of the likelihood and two Taylor expansions before taking powers
of the one-observation moment.
-/

noncomputable section
namespace Rati.SLT
open Rati.Learning MeasureTheory Filter Set
open scoped Topology

variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]
  {Q : ProbDist X ℝ} {C s δ a : ℝ}

theorem uniform_support_bound (Q : ProbDist X ℝ) (hC : 0 < C) (ha : 0 < a) :
    ∃ κ > (0 : ℝ), ∀ f : X → ℝ, C * (∫ x, f x ^ 2 ∂Q.toPMF.toMeasure) ≤ κ →
      ∀ᵐ x ∂Q.toPMF.toMeasure, |f x| ≤ a := by
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x : X, Q x ≠ 0 → t ≤ C * (Q x * a ^ 2) := by
    refine eventually_all.mpr fun x => ?_
    by_cases hx : Q x = 0
    · exact Eventually.of_forall fun _ h => (h hx).elim
    have hp := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hx)
    exact (eventually_mem_set.mpr (Ioo_mem_nhdsGT (show 0 < C * (Q x * a ^ 2) by
      positivity))).mono fun _ hy _ => hy.2.le
  obtain ⟨κ, hκ, hk⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and ht).exists
  refine ⟨κ, hκ, fun f hf => ?_⟩
  filter_upwards [ae_support Q] with x hx
  rw [ProbDist.integral_toPMF, ProbDist.expect] at hf
  have h := (mul_le_mul_iff_right₀ hC).mp (hf.trans (hk x hx))
  have hu := (Finset.single_le_sum (f := fun i => Q i * f i ^ 2)
    (fun i _ => mul_nonneg (Q.nonneg i) (sq_nonneg _)) (Finset.mem_univ x)).trans h
  have hh := (mul_le_mul_iff_right₀ (lt_of_le_of_ne (Q.nonneg x) (Ne.symm hx))).mp hu
  exact (sq_le_sq.mp hh).trans_eq (abs_of_pos ha)

theorem local_likelihood_power (Q : ProbDist X ℝ) (hC : 0 < C) (hs : 0 < s) (hδ : 0 < δ) :
    let q := Q.toPMF.toMeasure
    ∃ κ > (0 : ℝ), ∀ f : X → ℝ, (∫ x, Real.exp (-f x) ∂q) = 1 →
      C * (∫ x, f x ^ 2 ∂q) ≤ (∫ x, f x ∂q) → (∫ x, f x ∂q) ≤ κ →
        (∫ x, Real.exp (s * -f x) ∂q) ≤ Real.exp ((s * (s - 1) + δ) * ∫ x, f x ∂q) := by
  intro q
  obtain ⟨a, ha, he⟩ := likelihood_taylor hs (mul_pos hδ hC)
  obtain ⟨κ, hκ, hsmall⟩ := uniform_support_bound Q hC ha
  refine ⟨κ, hκ, fun f hf hr h => ?_⟩
  have hi := integral_mono_ae Integrable.of_finite Integrable.of_finite
    ((hsmall f (hr.trans h)).mono fun _ hx => he _ hx)
  change (∫ x, Real.exp (s * -f x) ∂q) ≤ (∫ x, 1 + s ^ 2 * (Real.exp (-f x) - 1) +
    s * (s - 1) * f x + δ * C * f x ^ 2 ∂q) at hi
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub Integrable.of_finite Integrable.of_finite, hf, integral_const,
    probReal_univ, one_smul] at hi
  refine hi.trans (le_trans ?_ (Real.add_one_le_exp _))
  linarith only [mul_le_mul_of_nonneg_left hr hδ.le]

end Rati.SLT
