/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DesignEnvelope
import Rati.Condensation.EmpiricalRate

/-!
# Fitting a decision experiment on an empirical law

The fitting estimate depends on the source alphabet alone.
It is uniform over the source probabilities, the target channel,
the tolerance and the report functions.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment Relative
variable {E D X : Type} [Fintype E] [Fintype D] {v t : ℝ}

theorem mean_offsets (μ : Law E) (s : Option Bool → E → ℝ)
    (b : ∀ i, μ.p.expect (s i) ≤ v)
    (l : ∀ i e, |s i e| ≤ (match i with | some _ => 1 | none => 2) * (-log (μ.p e)))
    (n : ℕ) [NeZero n] :
    n * (μ.iid n).p.expect (fun w => max (max ((Law.empirical w).expect (s (some false)))
      ((Law.empirical w).expect (s (some true)))) ((Law.empirical w).expect (s none))) ≤
        n * v + 2 * √(n * (Fintype.card E:ℝ)) := by
  have r := max_charge μ (s (some false)) (s (some true)) (s none) (v := v)
    ⟨b _,b _,b _⟩ n
  have a (w : Sample E n) (f : E → ℝ) :
      n * (Law.empirical w).expect f = ∑ i, f (w i) := by
    rw [Law.empirical_expect,mul_inv_cancel_left₀ (by exact_mod_cast NeZero.ne n)]
  rw [← expect_const_mul]
  simp only [mul_max_of_nonneg _ _ (Nat.cast_nonneg n),a]
  refine ((μ.iid n).p.expect_mono r).trans ?_
  rw [expect_add,expect_add,expect_add,expect_const]
  have k (i : Bool) := deviation μ (s (some i)) (c := 1) zero_le_one (l (some i)) n
  linarith only [k false,k true,deviation μ (s none) zero_le_two (l none) n]

def fitting (d n : ℕ) := 2 * √(n * (d:ℝ)) + (d - 1 : ℝ)

variable [Nonempty D]

theorem empirical_design (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (n : ℕ) [NeZero n] :
    (μ.iid n).p.expect (fun w => n * designPrice x K t (Law.empirical w)) ≤
      n * minimumPrice μ x K t + fitting (Fintype.card E) n := by
  obtain ⟨c,s,b,l,e⟩ := design_envelope μ x K a
  have bound (w : Sample E n) := (e (Law.empirical w)).trans
    (add_le_add le_rfl (divergence_bound μ (Law.empirical w).nonneg))
  rw [expect_const_mul]
  refine (mul_le_mul_of_nonneg_left ((μ.iid n).p.expect_mono bound)
    (Nat.cast_nonneg n)).trans ?_
  rw [expect_add,expect_add,empirical_unbiased,mul_add,mul_add,empirical_chi,fitting]
  linarith only [mean_offsets μ s b l n]

end Rati.Condensation.TwoReader.Histogram
