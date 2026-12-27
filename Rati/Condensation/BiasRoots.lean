/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.RootComparisons
public import Mathlib.LinearAlgebra.Lagrange

/-!
# The complex roots as an alphabet for a finite interpolation problem

Only the real roots in the open unit interval represent other coin
laws. The remaining roots also constrain the coefficients.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial BitPoly

structure Bias (Q : ℤ[X]) (p : ℝ) : Prop where
  irred : Irreducible Q
  root : aeval p Q = 0
  left : IsUnit (eval 0 Q)
  right : IsUnit (eval 1 Q)
  inside : p ∈ Set.Ioo (0:ℝ) 1

abbrev Node (Q : ℤ[X]) := ↥(Q.aroots ℂ).toFinset

def point (Q : ℤ[X]) (i : Node Q) := i.val

variable {Q : ℤ[X]} {p : ℝ}

theorem node_root (i : Node Q) : aeval (point Q i) Q = 0 :=
  (mem_aroots.mp (Multiset.mem_toFinset.mp i.property)).2

theorem node_inj (Q : ℤ[X]) : Injective (point Q) := Subtype.val_injective

namespace Bias

variable (h : Bias Q p)

def main : Node Q := ⟨p,Multiset.mem_toFinset.mpr (mem_aroots.mpr
  ⟨h.irred.ne_zero,(aeval_algHom_apply (Complex.ofRealHom.toIntAlgHom) p Q).trans
    (by rw [h.root,map_zero])⟩)⟩

@[simp] theorem main_point : point Q h.main = p := rfl

include h

theorem count : Fintype.card (Node Q) = Q.natDegree := by
  have v : Irreducible (Q.map (algebraMap ℤ ℚ)) :=
    ((primitive h.irred h.root).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp h.irred
  have s := v.separable.map (f := algebraMap ℚ ℂ)
  rw [Polynomial.map_map,RingHom.ext_int
    ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ)) (algebraMap ℤ ℂ)] at s
  rw [Fintype.card_coe,aroots,Multiset.toFinset_card_of_nodup (nodup_roots s),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots]
  exact natDegree_map_eq_of_injective (by intro a b e; simpa using e) _

theorem pos : 0 < Q.natDegree := by
  let : Nonempty (Node Q) := ⟨h.main⟩
  rw [← h.count]
  exact Fintype.card_pos

theorem nonzero (i : Node Q) : point Q i ≠ 0 := by
  intro e
  have a := node_root i
  rw [e,aeval_def,eval₂_at_zero] at a
  exact h.left.ne_zero (by simpa [coeff_zero_eq_eval_zero] using a)

theorem ne_one (i : Node Q) : point Q i ≠ 1 := by
  intro e
  have a := node_root i
  rw [e,aeval_def,← map_one (algebraMap ℤ ℂ),eval₂_hom] at a
  exact h.right.ne_zero (by simpa using a)

end Bias

end Rati.Condensation.Law.Marginal.Consensus
