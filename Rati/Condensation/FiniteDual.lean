/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OrbitIndependence

/-!
# Finite interpolation on field embeddings
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {J : Type} [Finite J] {b : J → ℝ}

private theorem total (h : LinearIndependent ℤ b) :
    Surjective (Finsupp.linearCombination ℂ (fun (i : Aut) j => act i (b j))) := by
  classical
  let _ := Fintype.ofFinite J
  let T := Finsupp.linearCombination ℂ (fun (i : Aut) j => act i (b j))
  apply LinearMap.range_eq_top.mp
  by_contra u
  obtain ⟨f,a,t⟩ := T.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr u)
  let c : J → ℂ := fun j => f (Pi.basisFun ℂ J j)
  have l (x : J → ℂ) : ∑ j, c j * x j = f x := by
    have g := congrArg f ((Pi.basisFun ℂ J).sum_repr x)
    simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,c,mul_comm] using g
  have w : ∑ j, c j • (fun i => act i (b j)) = 0 := by
    ext1 i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    rw [l (fun j => act i (b j))]
    have g := t (T.mem_range_self (Finsupp.single i 1))
    rw [LinearMap.mem_ker] at g
    simpa [T,Finsupp.linearCombination_single] using g
  have z (j) := linearIndependent_iff'.mp (orbit_independent h) univ c w j (mem_univ j)
  apply a
  apply LinearMap.ext
  intro x
  rw [← l]
  simp [z]

def ident : Aut := RingEquiv.refl ℂ

@[simp] theorem ident_apply (x : ℂ) : ident x = x := rfl

/-- A finite set of embeddings suffices to recover every coordinate,
and we can always include the original embedding. -/
theorem finite_dual [DecidableEq J] (h : LinearIndependent ℤ b) :
    ∃ (I : Type) (_ : Fintype I) (i : I → Aut) (o : I) (d : J → I → ℂ),
      i o = ident ∧ ∀ j k, ∑ z, d j z * act (i z) (b k) = if j = k then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite J
  choose f v using fun j : J => total h (fun k => if j = k then 1 else 0)
  let S := insert ident (univ.biUnion (fun j => (f j).support))
  refine ⟨S,inferInstance,Subtype.val,⟨ident,mem_insert_self ..⟩,fun j i => f j i.val,
    rfl,fun j k => ?_⟩
  have e := congrFun (v j) k
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul] at e
  refine Eq.trans (sum_attach S (fun a => f j a * act a (b k))) (Eq.trans ?_ e)
  symm
  exact sum_subset (fun i l => mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,l⟩))
    fun i _ l => by rw [Finsupp.notMem_support_iff.mp l,zero_mul]

end Rati.Condensation.Law.Marginal.Arithmetic
