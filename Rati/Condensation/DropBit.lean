/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SupplyFactor
import Rati.Condensation.PairAlgebraic

/-!
# Specializing an independent bit

Give each input letter an additional bit with bias transcendental
over a field containing the old weights. Every event of algebraic
mass over this field has exactly the same mass if we fill the
entire auxiliary word with false.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Polynomial
variable {E D : Type} [Fintype E] {σ : Law E} {τ : Law Bool}
    {n : ℕ} {F : IntermediateField ℚ ℝ}

def fill (x : Fin n → E) : Fin n → E × Bool := fun i => (x i,false)

private def biasPoly (F : IntermediateField ℚ ℝ) (v : Fin n → Bool) : F[X] :=
  ∏ i, if v i then X else 1 - X

private theorem at_bias (τ : Law Bool) (v : Fin n → Bool) :
    aeval (τ.p true) (biasPoly F v) = (τ.iid n).p v := by
  have e := τ.p.sum_eq_one
  rw [Fintype.sum_bool] at e
  rw [biasPoly,map_prod,iid_apply]
  refine prod_congr rfl fun i _ => ?_
  cases h : v i <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_sub,map_one,aeval_X]
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm,e])

private theorem at_false (v : Fin n → Bool) :
    aeval (0 : ℝ) (biasPoly F v) = if v = (fun _ => false) then 1 else 0 := by
  rw [biasPoly,map_prod]
  split
  · subst v
    simp
  next h =>
    obtain ⟨i,e⟩ := ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [Bool.eq_true_of_not_eq_false e])

/-- No randomness is used in the substitution. Even the number
of old letters stays exactly the same. -/
theorem specialize_mass (m : ∀ e, σ.p e ∈ F) (t : Transcendental F (τ.p true))
    (f : (Fin n → E × Bool) → D) (d : D)
    (a : IsAlgebraic F (((σ.prod τ).iid n).mass f d)) :
    (σ.iid n).mass (f ∘ fill) d = ((σ.prod τ).iid n).mass f d := by
  classical
  let c (x : Fin n → E) : F := ⟨(σ.iid n).p x,by
    rw [iid_apply]
    exact F.prod_mem fun _ _ => m _⟩
  let p : F[X] := ∑ x : Fin n → E, ∑ v : Fin n → Bool,
    if f (Tape.join (x,v)) = d then C (c x) * biasPoly F v else 0
  have u : aeval (τ.p true) p = ((σ.prod τ).iid n).mass f d := by
    rw [← (Tape.paired σ τ n).mass,mass,Fintype.sum_prod_type]
    simp only [p,map_sum,comp_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
    split
    · rw [map_mul,aeval_C,at_bias,Law.prod_apply]
      rfl
    exact map_zero _
  have z : aeval (0 : ℝ) p = (σ.iid n).mass (f ∘ fill) d := by
    rw [mass]
    simp only [p,map_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (fun _ => false)]
    · change _ = if f (Tape.join (x,fun _ => false)) = d then _ else _
      split
      · rw [map_mul,aeval_C,at_false,ite_eq_left rfl,mul_one]
        rfl
      exact map_zero _
    · intro v _ h
      split
      · rw [map_mul,at_false,ite_eq_right h,mul_zero]
      exact map_zero _
    simp
  have b : p.natDegree = 0 := by
    by_contra v
    have w : p ≠ 0 := fun h => v (by rw [h,natDegree_zero])
    exact t.aeval p v (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr w)) (u.symm ▸ a)
  rw [← z,← u,eq_C_of_natDegree_eq_zero b,aeval_C,aeval_C]

end Rati.Condensation.Law.Marginal.Arithmetic
