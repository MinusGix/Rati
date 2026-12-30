/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoad

/-!
# Bounded costs of nonnegative positions

The simultaneous loss constraint is preserved when a single unit is
purchased. Testing all positions is therefore at least as strong as a
uniform pointwise bound.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset

variable {World : Type*} {W : WorldStream World} {pay : World → ℕ → ℚ}
  {a b x y : ℕ → ℚ}

theorem Cost.add (left : Cost W pay a) (right : Cost W pay b) :
    Cost W pay (fun n => a n + b n) := by
  obtain ⟨p, B, cap⟩ := left
  obtain ⟨q, C, bound⟩ := right
  refine ⟨fun n => add_nonneg (p n) (q n), B + C, fun x hx n => ?_⟩
  simp only [mul_add, sum_add_distrib]
  exact add_le_add (cap x hx n) (bound x hx n)

theorem Cost.scale (cost : Cost W pay a) {c : ℚ} (nn : 0 ≤ c) :
    Cost W pay (fun n => c * a n) := by
  obtain ⟨p, B, cap⟩ := cost
  refine ⟨fun n => mul_nonneg nn (p n), c * B, fun x hx n => ?_⟩
  simp only [mul_left_comm (x _) c, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (cap x hx n) nn

theorem Cost.of_finiteCost (h : OpenDays W pay) (cost : FiniteCost a) : Cost W pay a := by
  obtain ⟨nn, B, cap⟩ := cost
  exact ⟨nn, B, fun x hx n => (sum_le_sum fun i _ =>
    mul_le_of_le_one_left (nn i) (hx.le_one h i)).trans (cap n)⟩

/-- Buying one share on a single date uses at most unit exposure. -/
theorem OpenDays.single (h : OpenDays W pay) (i : ℕ) :
    Feasible W pay (fun j => if j = i then 1 else 0) := by
  refine ⟨fun j => by by_cases eq : j = i <;> simp [eq], fun t w hw => ?_⟩
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range]
  split
  · next past => exact (h.loss hw (Nat.le_of_lt_succ past)).2
  exact zero_le_one

theorem Tails.pointwise (cost : Tails W pay a) (h : OpenDays W pay)
    (m : ℕ) {ε : ℚ} (pos : 0 < ε) :
    ∃ n ≥ m, ∀ i ≥ n, a i ≤ ε := by
  obtain ⟨n, le, quiet⟩ := cost.2 m pos
  refine ⟨n, le, fun i hi => ?_⟩
  have hit := quiet _ (h.single i) (i + 1) (Nat.le_succ_of_le hi)
  simpa [ite_mul, hi] using hit

end Rati.LogicalInduction.Universal.Effective.Load
