/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RealPlaces

/-!
# Density of separating subrings with a common contraction

On a finite set the closure of a subring containing one function
valued strictly between zero and one has every constant. If the
subring separates points, it is dense.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Filter Topology
variable {I : Type} [Finite I] {A : Subring (I → ℝ)} {q : I → ℝ}

private theorem reciprocal (h : q ∈ A) (p : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (b : 0 < n) : (fun _ : I => (n : ℝ)⁻¹) ∈ A.topologicalClosure := by
  have t : ∀ᶠ k : ℕ in atTop, ∀ i, (n : ℝ) * q i ^ k < 1 := by
    refine eventually_all.mpr fun i => ?_
    have v := tendsto_pow_atTop_nhds_zero_of_lt_one (p i).1.le (p i).2
    exact (v.const_mul (n : ℝ)).eventually_lt_const (by simp)
  obtain ⟨k,w⟩ := t.exists
  let f (j : ℕ) := q ^ k * ∑ a ∈ range j, (1 - n * q ^ k) ^ a
  have u (j : ℕ) : f j ∈ A :=
    mul_mem (pow_mem h _) (sum_mem fun _ _ =>
      pow_mem (sub_mem (one_mem _) (mul_mem (natCast_mem _ _) (pow_mem h _))) _)
  refine A.isClosed_topologicalClosure.mem_of_tendsto (f := f) (b := atTop)
    (tendsto_pi_nhds.mpr fun i => ?_) (Eventually.of_forall fun j => A.le_topologicalClosure (u j))
  have r := pow_pos (p i).1 k
  have l : 1 - n * q i ^ k < 1 := sub_lt_self _ (by positivity)
  have v := (hasSum_geometric_of_lt_one (sub_nonneg.mpr (w i).le) l).tendsto_sum_nat
  have e : q i ^ k * (1 - (1 - n * q i ^ k))⁻¹ = (n : ℝ)⁻¹ := by
    rw [sub_sub_cancel]
    field_simp
  simpa only [f,Pi.mul_apply,Pi.pow_apply,Finset.sum_apply,Pi.sub_apply,
    Pi.one_apply,Pi.natCast_apply,e]
    using v.const_mul (q i ^ k)

theorem dense_constants (h : q ∈ A) (p : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    (fun _ : I => x) ∈ A.topologicalClosure := by
  refine Rat.denseRange_cast.induction_on
    (p := fun y : ℝ => (fun _ : I => y) ∈ A.topologicalClosure)
    x (A.isClosed_topologicalClosure.preimage (show Continuous (fun y : ℝ => fun _ : I => y)
      from continuous_pi fun _ => continuous_id)) (fun a => ?_)
  have v := mul_mem (intCast_mem A.topologicalClosure a.num) (reciprocal h p a.den_pos)
  convert v using 1
  funext i
  simp [Rat.cast_def,div_eq_mul_inv]

theorem dense_subring (h : q ∈ A) (p : ∀ i, q i ∈ Set.Ioo (0 : ℝ) 1)
    (s : ∀ i j : I, i ≠ j → ∃ g ∈ A, g i ≠ g j) : Dense (A : Set (I → ℝ)) := by
  classical
  let _ := Fintype.ofFinite I
  have d := dense_constants h p
  have e (i j : I) : ∃ f ∈ A.topologicalClosure, f i = 1 ∧ (i ≠ j → f j = 0) := by
    by_cases b : i = j
    · exact ⟨1,one_mem _,rfl,fun t => (t b).elim⟩
    obtain ⟨g,u,a⟩ := s i j b
    refine ⟨_,mul_mem (sub_mem (A.le_topologicalClosure u) (d (g j))) (d (g i - g j)⁻¹),?_,?_⟩
    · exact mul_inv_cancel₀ (sub_ne_zero.mpr a)
    intro _
    simp
  choose f m v w using e
  intro x
  let t (i : I) := (fun _ : I => x i) * ∏ j, f i j
  have z : ∑ i, t i ∈ A.topologicalClosure :=
    sum_mem fun i _ => mul_mem (d _) (prod_mem fun j _ => m i j)
  have y : ∑ i, t i = x := by
    ext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp [t,Finset.prod_apply,v]
    · intro j _ l
      simp only [t,Pi.mul_apply,Finset.prod_apply]
      rw [prod_eq_zero (f := fun c => f j c i) (mem_univ i) (w j i l),mul_zero]
    simp
  rw [y] at z
  exact z

end Rati.Condensation.Law.Marginal.Arithmetic
