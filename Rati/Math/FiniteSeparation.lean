/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Pi

/-!
# A linear test for membership in a finite convex hull
-/

public section

namespace Rati.Math

open Set

/-- A vector is in the convex hull of a finite collection as soon
as each linear objective can be matched by a single member. The
matching member may vary with the objective. -/
theorem mem_hull_of_scores {I A : Type*} [Fintype I] [Finite A] (f : A → I → ℝ)
    (x : I → ℝ) (h : ∀ u : I → ℝ, ∃ a, ∑ i, x i * u i ≤ ∑ i, f a i * u i) :
    x ∈ convexHull ℝ (range f) := by
  classical
  by_contra out
  obtain ⟨φ,c,k,l⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      ((finite_range f).isClosed_convexHull ℝ) out
  let u : I → ℝ := fun i => φ (Pi.single i 1)
  have e (y : I → ℝ) : φ y = ∑ i, y i * u i := by
    conv => lhs; rw [pi_eq_sum_univ' y]
    simp only [map_sum,map_smul,smul_eq_mul,u]
  obtain ⟨a,b⟩ := h u
  have t := k (f a) (subset_convexHull ℝ _ (mem_range_self a))
  exact (t.trans l).not_ge (by rwa [e,e])

end Rati.Math
