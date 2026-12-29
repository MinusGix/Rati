/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalVanishing

/-!
# A vanishing error with bounded squares and unbounded cost

A scaled harmonic error works over any Archimedean ordered field.
Telescoping bounds the squares. Every tail contains a finite block
whose absolute cost is at least half the initial charge.
-/

namespace Rati.LogicalInduction.Branching.Surrogate

open Universal

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a ε : R} {u : ℕ → R}

/-- The initial charge is `a`. -/
def charge (a : R) (i : ℕ) := a / (i + 1)

theorem charge_pos (pos : 0 < a) (i : ℕ) : 0 < charge a i := by
  unfold charge
  positivity

theorem charge_le (nn : 0 ≤ a) (i : ℕ) : charge a i ≤ a :=
  div_le_self nn (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem vanishes [Archimedean R] (a : R) (pos : 0 < ε) :
    ∃ m, ∀ i ≥ m, charge a i < ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (a / ε)
  refine ⟨m, fun i hi => (div_lt_iff₀ (by positivity : (0 : R) < i + 1)).mpr ?_⟩
  rw [mul_comm]
  exact (div_lt_iff₀ pos).mp (hm.trans (lt_add_of_le_of_pos (Nat.cast_le.mpr hi) zero_lt_one))

/-- Telescope against the one-step fall in charges. -/
theorem squares (pos : 0 < a) (n : ℕ) :
    ∑ i ∈ Finset.range n, charge a i ^ 2 ≤ 2 * a ^ 2 := by
  have step (i : ℕ) : charge a i ^ 2 ≤ 2 * a * (charge a i - charge a (i + 1)) := by
    simp only [charge, Nat.cast_add, Nat.cast_one]
    field_simp
    linarith [mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α := R) i)]
  refine le_trans (Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)) ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub', show charge a 0 = a by simp [charge]]
  linarith [mul_pos pos (charge_pos pos n)]

theorem block (pos : 0 < a) (m : ℕ) :
    a / 2 ≤ ∑ i ∈ Finset.Ico m (m + (m + 1)), charge a i := by
  have step (i : ℕ) (hi : i ∈ Finset.Ico m (m + (m + 1))) :
      a / (2 * (m + 1)) ≤ charge a i := by
    have le : i + 1 ≤ 2 * (m + 1) := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    apply div_le_div_of_nonneg_left pos.le (by positivity)
    exact_mod_cast le
  refine le_trans ?_ (Finset.sum_le_sum step)
  rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  exact le_of_eq (by field_simp)

theorem infinite_cost [Archimedean R] (pos : 0 < a) : ¬ FiniteCost (charge a) := by
  rintro ⟨nn, B, cap⟩
  obtain ⟨m, _, tail⟩ := quiet_tail nn cap 0 (by positivity : 0 < a / 4)
  linarith [block pos m, tail m le_rfl _ (Nat.le_add_right m (m + 1))]

end Rati.LogicalInduction.Branching.Surrogate
