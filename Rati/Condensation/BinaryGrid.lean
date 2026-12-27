/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Signed weights with a common binary denominator
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal
open Finset

variable {b c : ℕ} {x y : ℝ}

/-- A signed multiple of the mass of one atom on b fair bits. -/
def OnGrid (b : ℕ) (x : ℝ) := ∃ z : ℤ, 2 ^ b * x = (z : ℝ)

namespace OnGrid

theorem zero : OnGrid b 0 := ⟨0, by simp⟩

theorem one : OnGrid b 1 := ⟨2 ^ b, by simp⟩

theorem unit (b : ℕ) : OnGrid b (1 / 2 ^ b) :=
  ⟨1, by rw [one_div, mul_inv_cancel₀ (by positivity), Int.cast_one]⟩

theorem nat (a : OnGrid b x) (p : 0 ≤ x) : ∃ k : ℕ, (k : ℝ) = 2 ^ b * x := by
  obtain ⟨z,h⟩ := a
  rw [h]
  have u : 0 ≤ (z : ℝ) := by rw [← h]; positivity
  exact ⟨z.toNat, by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast u)⟩

theorem mono (a : OnGrid b x) (h : b ≤ c) : OnGrid c x := by
  obtain ⟨z,e⟩ := a
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(2 : ℤ)^k * z, by rw [pow_add,mul_comm (2^b), mul_assoc, e]; push_cast; rfl⟩

theorem add (a : OnGrid b x) (h : OnGrid b y) : OnGrid b (x + y) := by
  obtain ⟨z,f⟩ := a
  obtain ⟨w,g⟩ := h
  exact ⟨z+w, by rw [mul_add,f,g,Int.cast_add]⟩

theorem neg (a : OnGrid b x) : OnGrid b (-x) := by
  obtain ⟨z,f⟩ := a
  exact ⟨-z, by rw [mul_neg,f,Int.cast_neg]⟩

theorem sub (a : OnGrid b x) (h : OnGrid b y) : OnGrid b (x - y) := a.add h.neg

theorem mul (a : OnGrid b x) (h : OnGrid c y) : OnGrid (b+c) (x*y) := by
  obtain ⟨z,f⟩ := a
  obtain ⟨w,g⟩ := h
  exact ⟨z*w, by rw [pow_add,mul_mul_mul_comm,f,g,Int.cast_mul]⟩

theorem sum {I : Type} {s : Finset I} {f : I → ℝ} (h : ∀ i ∈ s, OnGrid b (f i)) :
    OnGrid b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | insert i s e ih =>
    rw [sum_insert e]
    exact (h i (mem_insert_self _ _)).add (ih fun j m => h j (mem_insert_of_mem m))

/-- Round down even when the starting mass is extremely small. -/
theorem down (b : ℕ) (h : 0 ≤ x) :
    ∃ y, OnGrid b y ∧ 0 ≤ y ∧ y ≤ x ∧ x - y ≤ 1 / 2 ^ b := by
  let k := ⌊2 ^ b * x⌋₊
  have p : 0 < (2:ℝ) ^ b := by positivity
  refine ⟨k / 2 ^ b, ⟨k, by rw [mul_div_cancel₀ _ p.ne',Int.cast_natCast]⟩,
    by positivity, (div_le_iff₀ p).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity)),?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ p, mul_comm,add_comm (1:ℝ)]
  exact (Nat.lt_floor_add_one _).le

end OnGrid

end Rati.Condensation.Law.Marginal
