/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! # Interpolating products of affine functions -/

@[expose] public section
noncomputable section
namespace Rati.Math.LineProducts
open Polynomial

variable {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R)

/-- A line through the specified values at zero and one in each coordinate. -/
def lines : R[X] := ∏ i, (C (a i) + X * C (b i - a i))

theorem eval_lines (t : R) :
    (lines a b).eval t = ∏ i, ((1-t) * a i + t * b i) := by
  rw [lines, eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp
  ring

theorem degree_one (x y : R) : (C x + X * C (y - x)).natDegree ≤ 1 := by
  refine le_trans (natDegree_add_le_of_le (show (C x).natDegree ≤ 1 by simp)
    (natDegree_mul_C_le X _)) ?_
  simpa using (natDegree_X_le (R := R))

theorem lines_degree : (lines a b).natDegree ≤ n :=
  (natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ => degree_one (a i) (b i)).trans
    (by simp))

theorem lines_coeff : (lines a b).coeff n = ∏ i, (b i - a i) := by
  simpa [lines, coeff_X_mul] using coeff_prod_of_natDegree_le Finset.univ
    (fun i => C (a i) + X * C (b i - a i)) 1 (fun _ _ => degree_one _ _)

/-- A common grid determines each polynomial of degree below its size. -/
theorem eq_on_grid [IsDomain R] {m : ℕ} {p q : R[X]} {s : Finset R}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) (hs : max m n < s.card)
    (he : ∀ t ∈ s, p.eval t = q.eval t) : p = q := by
  rw [← sub_eq_zero]
  by_contra h
  refine (not_le.mpr hs) ((card_le_degree_of_subset_roots (p := p-q) ?_).trans
    (natDegree_sub_le_of_le hp hq))
  intro t ht
  rw [mem_roots h, IsRoot, eval_sub, sub_eq_zero]
  exact he t ht

end Rati.Math.LineProducts
