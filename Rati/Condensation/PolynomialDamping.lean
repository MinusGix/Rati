/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BernsteinPositive
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bounded integer polynomial corrections with prescribed slopes
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set
variable {A B : ℤ[X]}

/-- Damping on a compact interval. Points where the multiplier
does not shrink must already have zero amplitude. -/
theorem damp (small : ∀ x ∈ Icc (0 : ℝ) 1, aeval x A ≠ 0 → |aeval x B| < 1) :
    ∃ k : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, |aeval x (A * B ^ k)| < 1 := by
  let U (k : ℕ) := {x : Icc (0 : ℝ) 1 | |aeval x.val (A * B ^ k)| < 1}
  have op (k) : IsOpen (U k) := isOpen_lt
    (((A * B ^ k).continuous_aeval.comp continuous_subtype_val).abs) continuous_const
  have cover : (univ : Set (Icc (0 : ℝ) 1)) ⊆ ⋃ k, U k := by
    intro x _
    apply mem_iUnion.mpr
    by_cases e : aeval x.val A = 0
    · exact ⟨0, by simp [U,e]⟩
    obtain ⟨k,b⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (abs_pos.mpr e))
      (small x x.property e)
    refine ⟨k, ?_⟩
    change |aeval x.val _| < 1
    rw [map_mul, map_pow, abs_mul, abs_pow, mul_comm]
    exact (lt_div_iff₀ (abs_pos.mpr e)).mp b
  have mono {k m : ℕ} (a : k ≤ m) : U k ⊆ U m := by
    intro x h
    simp only [U,mem_ofPred_eq,map_mul,map_pow,abs_mul,abs_pow] at h ⊢
    by_cases e : aeval x.val A = 0
    · simp [e]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (abs_nonneg _) (small x x.property e).le a) (abs_nonneg _)) h
  obtain ⟨k,w⟩ := isCompact_univ.elim_directed_cover U op cover
    (fun i j => ⟨max i j, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
  exact ⟨k,fun x l => w (mem_univ (⟨x,l⟩ : Icc (0 : ℝ) 1))⟩

/-- The probability of an ordered mismatch. -/
def cross : ℤ[X] := X * (1 - X)

theorem cross_le {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ aeval x cross ∧ aeval x cross ≤ 1/4 := by
  rw [cross, map_mul, map_sub, map_one, aeval_X]
  exact ⟨mul_nonneg h.1 (sub_nonneg.mpr h.2),by nlinarith only [sq_nonneg (x-1/2)]⟩

/-- Shrink A without changing its zeros or the derivative at any zero. -/
theorem bounded_factor (v : ∀ x ∈ Icc (0 : ℝ) 1, aeval x A ≠ 0 → 0 < aeval x cross) :
    ∃ R : ℤ[X], (∀ x ∈ Icc (0 : ℝ) 1, |aeval x (A * R)| < 1) ∧
      ∀ p : ℝ, aeval p A = 0 → aeval p R = 1 := by
  obtain ⟨m,h⟩ := damp (A := A ^ 2) (B := cross) (fun x l _ => by
    have u := cross_le l
    rw [abs_of_nonneg u.1]
    exact u.2.trans_lt (by norm_num))
  let B := 1 - A ^ 2 * cross ^ m
  have s : ∀ x ∈ Icc (0 : ℝ) 1, aeval x A ≠ 0 → |aeval x B| < 1 := by
    intro x l a
    have r := (abs_lt.mp (h x l)).2
    have t : 0 < aeval x (A ^ 2 * cross ^ m) := by
      rw [map_mul, map_pow, map_pow]
      exact mul_pos (sq_pos_of_ne_zero a) (pow_pos (v x l a) m)
    unfold B
    rw [abs_lt,map_sub,map_one]
    constructor <;> linarith only [r,t]
  obtain ⟨k,b⟩ := damp s
  exact ⟨B ^ k,b,fun p y => by simp [B,y]⟩

end Rati.Condensation.Law.BitPoly
