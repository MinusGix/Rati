/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field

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

/-- A finite minimax principle. If each test in a convex family
has a nonnegative coordinate, one probability vector gives a
nonnegative average for all tests at once. The family itself
need not be finite, closed or bounded. -/
theorem mixture_of_nonneg {I : Type*} [Fintype I] [Nonempty I]
    {T : Set (I → ℝ)} (conv : Convex ℝ T) (h : ∀ v ∈ T, ∃ i, 0 ≤ v i) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ ∀ v ∈ T, 0 ≤ ∑ i, p i * v i := by
  classical
  rcases eq_empty_or_nonempty T with rfl|ht
  · exact ⟨Pi.single (Classical.arbitrary I) 1,by
      intro i
      simp [Pi.single_apply]
      split <;> simp,by simp,by simp⟩
  let S : Set (I → ℝ) := Set.pi univ fun _ => Iio 0
  let U := convexHull ℝ (insert 0 T)
  have zero : (0 : I → ℝ) ∈ U := subset_convexHull ℝ _ (mem_insert _ _)
  have disj : Disjoint S U := by
    rw [disjoint_left]
    intro v a b
    rw [show U = ⋃ y ∈ T, segment ℝ 0 y by
      rw [show U = _ from convexHull_insert ht,conv.convexHull_eq,convexJoin_singleton_left]] at b
    obtain ⟨y,c,t⟩ := mem_iUnion₂.mp b
    obtain ⟨i,m⟩ := h y c
    obtain ⟨r,s,_,hs,_,rfl⟩ := t
    exact (not_lt_of_ge (mul_nonneg hs m)) (by simpa using a i (mem_univ i))
  have so : IsOpen S := isOpen_set_pi (finite_univ) fun _ _ => isOpen_Iio
  have sc : Convex ℝ S := convex_pi fun _ _ => convex_Iio _
  obtain ⟨φ,c,g,b⟩ := geometric_hahn_banach_open sc so (convex_convexHull ℝ _) disj
  have le (v : I → ℝ) (e : ∀ i, v i ≤ 0) : φ v ≤ c := by
    have a : v ∈ closure S := by
      unfold S
      rw [closure_pi_set]
      intro i _
      simpa only [closure_Iio,mem_Iic] using e i
    exact closure_minimal (show S ⊆ {x | φ x ≤ c} from fun x t => (g x t).le)
      (isClosed_le φ.continuous continuous_const) a
  have cc : c = 0 := by simpa using le_antisymm (b 0 zero) (le 0 fun _ => le_rfl)
  subst c
  let w : I → ℝ := fun i => φ (Pi.single i 1)
  have dot (v : I → ℝ) : φ v = ∑ i, w i * v i := by
    conv => lhs; rw [pi_eq_sum_univ' v]
    simp only [map_sum,map_smul,smul_eq_mul,w,mul_comm]
  have pos (i : I) : 0 ≤ w i := by
    have k := le (-(Pi.single i 1)) fun j => by
      simp [Pi.single_apply]
      split <;> simp
    simpa [w] using k
  have sum : 0 < ∑ i, w i := by
    have k := g (-1) (fun i _ => by simp)
    simpa [dot] using k
  refine ⟨fun i => w i / ∑ j, w j,fun i => div_nonneg (pos i) sum.le,?_,?_⟩
  · rw [← Finset.sum_div,div_self sum.ne']
  intro v a
  simp only [div_mul_eq_mul_div,← Finset.sum_div,← dot]
  exact div_nonneg (b v (subset_convexHull ℝ _ (mem_insert_of_mem _ a))) sum.le

end Rati.Math
