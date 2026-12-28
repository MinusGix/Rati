/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PassagePowers
import Mathlib.Analysis.PSeries

/-!
# Turning polynomial waiting probabilities into moment cutoffs
-/

noncomputable section
namespace Rati.Learning.Classification.PrefixEvent

open MeasureTheory Filter
open scoped ENNReal

variable {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
  {A : PrefixEvent E} {P : Measure (ℕ → E)} [IsFiniteMeasure P] {p q c : ℝ}

private theorem summable_compare {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (he : ∀ᶠ n in atTop, f n ≤ g n) (hg : Summable g) : Summable f := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  rw [← summable_nat_add_iff k] at hg ⊢
  exact hg.of_nonneg_of_le (fun _ => hf _) fun n => hk _ (Nat.le_add_left k n)

/-- Upper bounds strictly above the target exponent suffice. -/
theorem moment_of_tail_upper (hp : 0 < p) (hpq : p < q)
    (h : ∀ᶠ n : ℕ in atTop, P.real {s | (n : WithTop ℕ) < A.first s} ≤
      c * (↑(n + 1) : ℝ) ^ (-q)) : A.moment P p ≠ ∞ := by
  rw [moment_finite_iff A P hp]
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr
    (show p - 1 + -q < -1 by linarith))
  refine summable_compare (fun _ => mul_nonneg (by positivity) measureReal_nonneg) ?_
    (hs.mul_left c)
  filter_upwards [h] with n hn
  refine (mul_le_mul_of_nonneg_left hn (by positivity :
    0 ≤ (↑(n + 1) : ℝ)^(p - 1))).trans_eq ?_
  rw [Real.rpow_add (by positivity),mul_left_comm]

/-- A lower bound at the target exponent already forces divergence. -/
theorem moment_of_tail_lower (hp : 0 < p) (hqp : q ≤ p) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, c * (↑(n + 1) : ℝ) ^ (-q) ≤
      P.real {s | (n : WithTop ℕ) < A.first s}) : A.moment P p = ∞ := by
  by_contra hf
  replace hf := (moment_finite_iff A P hp).mp hf
  have hs : Summable (fun n : ℕ => (↑(n + 1) : ℝ) ^ (p - 1 + -q)) := by
    refine summable_compare (fun _ => by positivity) ?_ (hf.div_const c)
    filter_upwards [h] with n hn
    rw [le_div_iff₀ hc, Real.rpow_add (by positivity), mul_assoc, mul_comm _ c]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  have ht := Real.summable_nat_rpow.mp ((summable_nat_add_iff 1
    (f := fun n : ℕ => (n : ℝ) ^ (p - 1 + -q))).mp hs)
  linarith

end Rati.Learning.Classification.PrefixEvent
