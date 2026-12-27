/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IndexChoice
import Rati.Condensation.BitRules
import Rati.Condensation.BiasInterior
import Rati.Condensation.UniformLabels

/-!
# The two and three letter branches from the endpoint conditions

The five labels have two equal masses followed by three equal
masses. Redrawing within either class preserves the whole law.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Table
open Finset Function Rati.Learning

open Polynomial BitPoly

abbrev Mixed := Fin 2 ⊕ Fin 3

def pair (x : Mixed) : Bool := Sum.elim (fun _ => true) (fun _ => false) x

def first : Mixed → Fin 2 → Mixed
  | .inl _, i => .inl i
  | .inr j, _ => .inr j

def second : Mixed → Fin 3 → Mixed
  | .inl i, _ => .inl i
  | .inr _, j => .inr j

structure EqualGroups (μ : Law Mixed) : Prop where
  left : ∀ i, μ.p (.inl i) = μ.p (.inl 0)
  right : ∀ j, μ.p (.inr j) = μ.p (.inr 0)

namespace EqualGroups
variable {μ : Law Mixed}

def two (a : EqualGroups μ) : Refresh μ (uniformOn (Fin 2)) where
  active := pair
  read := Sum.elim id (fun _ => 0)
  replace := first
  stable := by rintro (x|x) u <;> rfl
  recover := by rintro (x|x) u h <;> simp_all [pair,first]
  same := by
    rintro (i|j)
    · fin_cases i <;>
        simp [mass,Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_succ,prod_apply,
          uncurry,first,uniformOn_uniform.value,a.left] <;> ring
    · fin_cases j <;>
        simp [mass,Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_succ,prod_apply,
          uncurry,first,uniformOn_uniform.value,a.right] <;> ring

def three (a : EqualGroups μ) : Refresh μ (uniformOn (Fin 3)) where
  active := fun x => !pair x
  read := Sum.elim (fun _ => 0) id
  replace := second
  stable := by rintro (x|x) u <;> rfl
  recover := by rintro (x|x) u h <;> simp_all [pair,second]
  same := by
    rintro (i|j)
    · fin_cases i <;>
        simp [mass,Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_succ,prod_apply,
          uncurry,second,uniformOn_uniform.value,a.left] <;> ring
    · fin_cases j <;>
        simp [mass,Fintype.sum_prod_type,Fintype.sum_sum_type,Fin.sum_univ_succ,prod_apply,
          uncurry,second,uniformOn_uniform.value,a.right] <;> ring

end EqualGroups

theorem mixed_alphabet {σ : Law Bool} {Q : ℤ[X]} (h : Consensus.Bias Q (σ.p true)) :
    ∃ μ : Law Mixed, EqualGroups μ ∧
      ∃ s : ℕ, ∃ f : (Fin s → Bool) → Mixed, (σ.iid s).Push μ f := by
  obtain ⟨A,B,S,a,b,c,z,e,t⟩ := positive_selectors h.left h.right
  let P : Mixed → ℤ[X] := Sum.elim (fun _ => A) ![B,B,S]
  have l : ∑ i, P i = 1 := by
    simpa [P,Fintype.sum_sum_type,Fin.sum_univ_succ,two_mul,← add_assoc] using z
  have u : ∀ i, Admissible (P i) := by
    rintro (i|j)
    · exact a
    fin_cases j <;> first | exact b | exact c
  obtain ⟨s,f,g⟩ := (partition l u).exists
  have v : ∑ i, aeval (σ.p true) (P i) = 1 := by rw [← map_sum,l,map_one]
  have w := e _ h.root
  have m := t _ h.inside
  have q (i) : 0 < aeval (σ.p true) (P i) := by
    rcases i with i|i
    · exact m.1
    fin_cases i <;> simpa [P,w] using m.2
  let μ : Law Mixed := ⟨⟨fun i => aeval (σ.p true) (P i),fun i => (q i).le,v⟩,q⟩
  refine ⟨μ,⟨fun _ => rfl,fun i => ?_⟩,s,f,fun i => ?_⟩
  · change aeval _ (P (.inr i)) = aeval _ B
    fin_cases i <;> simp [P,w]
  rw [← mass_eval,g]

end Rati.Condensation.Law.Marginal.Table
