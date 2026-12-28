/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DyadicStream
import Rati.Learning.SequentialDecision

/-!
# Turning a fixed-sample procedure into a safe sequence

At doubling times use the smallest integer precision covering the
allocated error charge. Hold that decision until the next check.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

namespace Dyadic

/-- Failure exponent at check `j` for a lifetime error budget `2⁻ᵏ`. -/
def exponent (k j : ℕ) := k + Nat.clog 2 ((j + 1) * (j + 2))

theorem exponent_budget (k j : ℕ) :
    1 / (2 : ℝ)^exponent k j ≤ budget (1 / 2^k) j := by
  rw [exponent, pow_add, budget, div_div]
  have h := Nat.le_pow_clog one_lt_two ((j+1)*(j+2))
  gcongr
  exact_mod_cast h

theorem exponent_le (k j : ℕ) : exponent k j ≤ k + ((j+1) + (j+2)) := by
  apply Nat.add_le_add_left
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)

/-- The extra precision grows slowly relative to the available data. -/
theorem exponent_sublinear (k : ℕ) :
    Tendsto (fun j => (exponent k j : ℝ) / 2^j) atTop (𝓝 0) := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 (show (1 : ℝ) < 2 by norm_num)
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)
  have ht := (h0.const_mul ((k : ℝ) + 3)).add (h1.const_mul 2)
  simp only [pow_zero, pow_one, mul_zero, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun j => by positivity) ?_
  intro j
  calc
    _ ≤ (((k + ((j+1)+(j+2)) : ℕ) : ℝ)) / 2^j :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (exponent_le k j)) (by positivity)
    _ = _ := by push_cast; ring

variable {Θ E A : Type*} [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E]
  {K : Channel Θ E ℝ} {f : Θ → A} {k : ℕ}

/-- Simultaneous control, even if the held decision subsequently changes. -/
theorem safe_hold {F : ∀ j : ℕ, (Fin (2 ^ j) → E) → Option A}
    (h : ∀ θ j, ((K θ).iid (2^j)).chance
      (fun w => ∃ a, F j w = some a ∧ a ≠ f θ) ≤ 1 / 2^exponent k j) :
    Safe K f (hold none F) (1 / 2^k) := by
  have hs := hasSum_budget (by positivity : (0 : ℝ) ≤ 1 / 2^k)
  intro θ
  have he := (K θ).checks_le (sizes := fun j => 2^j)
    (Q := fun j w => ∃ a, F j w = some a ∧ a ≠ f θ)
    hs.summable (fun j => (h θ j).trans (exponent_budget k j))
  refine le_trans (measureReal_mono ?_) (he.trans hs.tsum_eq.le)
  rintro x ⟨n,a,ha,hne⟩
  by_cases hn : n = 0
  · simp [hold,hn] at ha
  rw [hold_prefix _ _ hn] at ha
  exact ⟨Nat.log 2 n,a,ha,hne⟩

end Dyadic

end Rati.Learning.Classification
