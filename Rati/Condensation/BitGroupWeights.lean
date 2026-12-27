/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitScale
import Rati.Condensation.BitLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Ring.GeomSum

/-!
# Flat probabilities for two groups of consecutive sizes
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set Finset Filter
variable {Q : ℤ[X]} {p : ℝ} {N : ℕ}

theorem interior_finite (h : Q ≠ 0) :
    {x | x ∈ Ioo (0 : ℝ) 1 ∧ aeval x Q = 0}.Finite := by
  have v : Function.Injective (algebraMap ℤ ℝ) := by intro x y e; simpa using e
  refine (finite_setOfPred_isRoot ((Polynomial.map_ne_zero_iff v).mpr h)).subset ?_
  rintro x ⟨_,a⟩
  rwa [aeval_def,eval₂_eq_eval_map] at a

/-- A small positive value with an arbitrary number of zero derivatives. -/
theorem small_flat (i : Irreducible Q) (z : aeval p Q = 0) (r N : ℕ) :
    ∃ F : ℤ[X], Q ^ r ∣ derivative F ∧ ∀ x ∈ Ioo (0 : ℝ) 1, aeval x Q = 0 →
      0 < aeval x F ∧ (N : ℝ) * aeval x F < 1 := by
  obtain ⟨M,h,b⟩ := scale_flat i z r
  obtain ⟨m,c⟩ := damp (A := C ((N : ℤ) * M)) (B := cross) (fun t v _ => by
    rw [abs_of_nonneg (cross_le v).1]
    exact (cross_le v).2.trans_lt (by norm_num))
  obtain ⟨F,e,a⟩ := b (cross ^ m)
  refine ⟨F,a,fun x u g => ?_⟩
  have l : 0 < aeval x cross := by
    rw [cross,map_mul,map_sub,map_one,aeval_X]
    exact mul_pos u.1 (sub_pos.mpr u.2)
  rw [e _ g, map_pow]
  refine ⟨mul_pos (by exact_mod_cast h) (pow_pos l _),?_⟩
  have t := (abs_lt.mp (c x (Ioo_subset_Icc_self u))).2
  simpa [mul_assoc] using t

private theorem decay (i : Irreducible Q) {U : ℤ[X]} (N : ℕ)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, aeval x Q = 0 → 0 < aeval x U ∧ aeval x U < 1) :
    ∃ m : ℕ, ∀ x ∈ Ioo (0 : ℝ) 1, aeval x Q = 0 →
      ((N : ℝ)+1) * aeval x U ^ m < 1 := by
  have t : ∀ᶠ m : ℕ in atTop, ∀ x ∈ {x | x ∈ Ioo (0 : ℝ) 1 ∧ aeval x Q = 0},
      ((N : ℝ)+1) * aeval x U ^ m < 1 := by
    refine (interior_finite i.ne_zero).eventually_all.mpr ?_
    rintro x ⟨v,b⟩
    obtain ⟨l,u⟩ := h x v b
    have y : 0 < (N : ℝ)+1 := by positivity
    obtain ⟨m,c⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr y) u
    refine (eventually_ge_atTop m).mono fun k d => ?_
    rw [mul_comm, ← lt_div_iff₀ y]
    exact (pow_le_pow_of_le_one l.le u.le d).trans_lt c
  obtain ⟨m,a⟩ := t.exists
  exact ⟨m,fun x v b => a x ⟨v,b⟩⟩

/-- At each interior root, N identical small masses and N+1 others
make a partition of unity. Both have the prescribed flatness. -/
theorem group_weights (i : Irreducible Q) (z : aeval p Q = 0) (l : 0 < N) (r : ℕ) :
    ∃ A B : ℤ[X], Q ^ r ∣ derivative A ∧ Q ^ r ∣ derivative B ∧
      C (N : ℤ) * A + C ((N : ℤ)+1) * B = 1 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, aeval x Q = 0 → 0 < aeval x A ∧ 0 < aeval x B := by
  obtain ⟨F,b,c⟩ := small_flat i z r N
  let U := 1 - C (N : ℤ) * F
  have y : 0 < (N : ℝ) := by exact_mod_cast l
  have u (x : ℝ) (v : x ∈ Ioo (0 : ℝ) 1) (a : aeval x Q = 0) :
      0 < aeval x U ∧ aeval x U < 1 := by
    simp only [U,map_sub,map_one,map_mul,map_natCast]
    exact ⟨sub_pos.mpr (c x v a).2,sub_lt_self _ (mul_pos y (c x v a).1)⟩
  obtain ⟨m,h⟩ := decay i N u
  let S := ∑ j ∈ range m, U ^ j
  let B := U ^ m
  let A := F * S - B
  have e : C (N : ℤ) * A + C ((N : ℤ)+1) * B = 1 := by
    have w : (U-1) * S = B-1 := mul_geom_sum U m
    unfold U at w
    unfold A
    rw [map_add,map_one]
    linear_combination -w
  have d (j : ℕ) : Q ^ r ∣ derivative (U ^ j) := by
    rw [derivative_pow]
    apply dvd_mul_of_dvd_right
    unfold U
    rw [map_sub,derivative_one,derivative_mul,derivative_C,zero_mul,zero_add,zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right b _)
  refine ⟨A,B,?_,d m,e,fun x v a => ?_⟩
  · unfold A
    rw [map_sub,derivative_mul]
    refine dvd_sub (dvd_add (dvd_mul_of_dvd_left b _) (dvd_mul_of_dvd_right ?_ _)) (d m)
    unfold S
    rw [derivative_sum]
    exact Finset.dvd_sum (fun j _ => d j)
  have w := congrArg (aeval x) e
  simp only [map_add,map_one,map_mul,map_natCast] at w
  have t : ((N : ℝ)+1) * aeval x B < 1 := by simpa only [B,map_pow] using h x v a
  refine ⟨pos_of_mul_pos_right (by linarith only [w,t] : 0 < (N : ℝ) * aeval x A) y.le,?_⟩
  simpa only [B,map_pow] using pow_pos (u x v a).1 m

end Rati.Condensation.Law.BitPoly
