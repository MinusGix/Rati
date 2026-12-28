/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LocalAccuracy
import Rati.Learning.StretchedExponential

/-!
# Weighted sums of mistake probabilities

For any prescribed sublinear exponent, strengthening it by a square
root makes the errors summable even after weighting by the prescribed
exponential and any power of the sample size.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {g : ℕ → ℝ} (E : Type*) [Fintype E]

/-- Sum of error probabilities after charging each error an exponential
weight and any fixed power of its time. The population is held fixed. -/
def WeightedErrors (g ε : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, Summable fun n : ℕ => (n : ℝ)^k * Real.exp (g n) * ε n

/-- Strengthen a prescribed rate without losing sublinearity. -/
theorem summable_exponent (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, Tendsto u atTop atTop ∧
      Tendsto (fun n => u n / (n : ℝ)) atTop (𝓝 0) ∧
      WeightedErrors g (rate E u) := by
  refine ⟨fun n => g n + Real.sqrt n, tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right (Real.sqrt_nonneg _)) hinf, ?_, ?_⟩
  · simpa only [add_div, add_zero] using hsub.add sqrt_sublinear
  intro k
  apply ((summable_sqrt_exp k).mul_left ((Fintype.card E : ℝ) * 2)).congr
  intro n
  unfold rate
  dsimp only
  rw [neg_add,Real.exp_add,Real.exp_neg (g n)]
  have hp := Real.exp_pos (g n)
  field_simp

theorem summable_bound {f g : ℕ → ℝ} (hs : Summable g)
    (hn : ∀ n, 0 ≤ f n) (hle : ∀ᶠ n in atTop, f n ≤ g n) : Summable f :=
  Summable.of_norm_bounded_eventually_nat hs
    (hle.mono fun n h => by rwa [Real.norm_of_nonneg (hn n)])

variable {E} {ε ε' : ℕ → ℝ}

theorem WeightedErrors.mono (h : WeightedErrors g ε) (hn : ∀ n, 0 ≤ ε' n)
    (hle : ∀ᶠ n in atTop, ε' n ≤ ε n) : WeightedErrors g ε' := by
  intro k
  apply summable_bound (h k) (fun n => mul_nonneg (by positivity) (hn n))
  filter_upwards [hle] with n he
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem WeightedErrors.summable (h : WeightedErrors g ε) (hn : ∀ n, 0 ≤ ε n)
    (hinf : Tendsto g atTop atTop) : Summable ε := by
  apply summable_bound (h 0) hn
  filter_upwards [hinf.eventually (eventually_ge_atTop 0)] with n hg
  rw [pow_zero, one_mul]
  exact le_mul_of_one_le_left (hn n) (Real.one_le_exp_iff.mpr hg)

end Rati.Learning.Classification
