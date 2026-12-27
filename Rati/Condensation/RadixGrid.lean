/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.IntegerMesh
public import Rati.Condensation.BinaryGrid
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Signed masses with b digits in an arbitrary radix

This is the real restriction of the complex interpolation grid.
Radix two gives the binary grid used by the square-root construction.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {N b c : ℕ} {x y : ℝ}

def Radix (N b : ℕ) (x : ℝ) := Mesh (N ^ b) x

namespace Radix

theorem iff : Radix N b x ↔ ∃ a : ℤ, (N:ℝ)^b * x = a := by
  constructor
  · intro h
    simpa only [Nat.cast_pow,Complex.ofReal_re] using Mesh.re h
  rintro ⟨a,e⟩
  exact ⟨a,by rw [Nat.cast_pow,← Complex.ofReal_natCast,← Complex.ofReal_pow,
    ← Complex.ofReal_mul,e,Complex.ofReal_intCast]⟩

theorem binary : Radix 2 b x ↔ OnGrid b x := by
  rw [iff]
  simp [OnGrid]

theorem re {z : ℂ} (t : Mesh (N ^ b) z) : Radix N b z.re :=
  iff.mpr (by simpa only [Nat.cast_pow] using t.re)

theorem zero : Radix N b 0 := by rw [Radix,Complex.ofReal_zero]; exact Mesh.zero
theorem one : Radix N b 1 := by rw [Radix,Complex.ofReal_one]; exact Mesh.one

theorem unit (h : 0 < N) (b : ℕ) : Radix N b (1 / (N:ℝ)^b) :=
  iff.mpr ⟨1,by rw [one_div,mul_inv_cancel₀ (by positivity),Int.cast_one]⟩

theorem nat (a : Radix N b x) (p : 0 ≤ x) : ∃ k : ℕ, (k : ℝ) = (N:ℝ)^b * x := by
  obtain ⟨z,h⟩ := iff.mp a
  rw [h]
  have u : 0 ≤ (z : ℝ) := by rw [← h]; positivity
  exact ⟨z.toNat,by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast u)⟩

theorem mono (h : Radix N b x) (l : b ≤ c) : Radix N c x :=
  Mesh.scale h (pow_dvd_pow _ l)

theorem add (h : Radix N b x) (g : Radix N b y) : Radix N b (x+y) := by
  rw [Radix,Complex.ofReal_add]; exact Mesh.add h g

theorem sub (h : Radix N b x) (g : Radix N b y) : Radix N b (x-y) := by
  rw [Radix,Complex.ofReal_sub]; exact Mesh.sub h g

theorem mul (h : Radix N b x) (g : Radix N c y) : Radix N (b+c) (x*y) := by
  rw [Radix,Complex.ofReal_mul,pow_add]; exact Mesh.mul h g

theorem sum {I : Type} {s : Finset I} {f : I → ℝ} (h : ∀ i ∈ s, Radix N b (f i)) :
    Radix N b (∑ i ∈ s, f i) := by
  rw [Radix,Complex.ofReal_sum]; exact Mesh.sum h

theorem down (n : 0 < N) (b : ℕ) (h : 0 ≤ x) :
    ∃ y, Radix N b y ∧ 0 ≤ y ∧ y ≤ x ∧ x - y ≤ 1 / (N:ℝ)^b := by
  let k := ⌊(N:ℝ)^b * x⌋₊
  have p : 0 < (N:ℝ) ^ b := by positivity
  refine ⟨k / (N:ℝ)^b, iff.mpr ⟨k,by rw [mul_div_cancel₀ _ p.ne',Int.cast_natCast]⟩,
    by positivity,(div_le_iff₀ p).mpr (by rw [mul_comm]; exact Nat.floor_le (by positivity)),?_⟩
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ p,mul_comm,add_comm (1:ℝ)]
  exact (Nat.lt_floor_add_one _).le

end Radix

end Rati.Condensation.Law.Marginal.Consensus
