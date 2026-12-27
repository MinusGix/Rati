/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitSelector
import Rati.Condensation.BitFixedPoint
import Rati.Condensation.BitResponse
import Rati.Condensation.SelectSlots

/-!
# Two rules that work simultaneously at every root
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Filter
variable {Q : ℤ[X]}

/-- First construct a gate whose total response is zero. -/
theorem Passes.gate (t : Passes Q) :
    ∃ (m : ℕ) (f : (Fin m → Bool) → Bool),
      ∀ σ : Law Bool, aeval (σ.p true) Q = 0 → BalancedDraw σ σ f := by
  obtain ⟨F,a,b,y⟩ := t.flat
  let P (d : Bool) := if d then F else 1 - F
  have s : ∑ d, P d = 1 := by simp [P]
  have u : ∀ d, Admissible (P d) := by
    rintro (_|_)
    · exact b
    exact a
  obtain ⟨m,f,h⟩ := (partition s u).exists
  have w : massPoly f true = F := h true
  exact ⟨m,f,fun σ e => balanced (by rw [w]; exact (y _ e).1)
    (by rw [w]; exact (y _ e).2)⟩

/-- At each root the five labels form a pair and a triple of equal masses.
Cycle both groups on three symbols, using the same two for the pair. -/
theorem selectors (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    ∃ (n : ℕ) (f g : (Fin n → Bool) → Fin 3), (∀ w, f w ≠ g w) ∧
      ∀ σ : Law Bool, aeval (σ.p true) Q = 0 →
      ∀ i, (σ.iid n).mass f i = (σ.iid n).mass g i := by
  obtain ⟨A,B,S,a,b,c,h,p⟩ := selector_polynomials l r
  let P : Fin 5 → ℤ[X] := ![A,A,B,B,S]
  have s : ∑ i, P i = 1 := by
    simpa [P,Fin.sum_univ_succ,← add_assoc] using h
  have u : ∀ i, Admissible (P i) := by
    intro i
    fin_cases i <;> first | exact a | exact b | exact c
  obtain ⟨n,f,v⟩ := (partition s u).exists
  let x : Fin 5 → Fin 3 := ![0,1,0,1,2]
  let y : Fin 5 → Fin 3 := ![1,0,1,2,0]
  have z : ∀ i, x i ≠ y i := by decide
  refine ⟨n,x ∘ f,y ∘ f,fun _ => z _,fun σ e d => ?_⟩
  have eq (g : Fin 5 → Fin 3) : (σ.iid n).mass (g ∘ f) d =
      ∑ i, aeval (σ.p true) (P i) * (if g i = d then 1 else 0) := by
    simp only [← v, mass_eval, group_on _ _ _ (fun _ => Finset.mem_univ _)
      (fun i => if g i = d then (1 : ℝ) else 0)]
    simp only [mass,mul_ite, mul_one, mul_zero, Function.comp_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h : g (f w) = d <;> simp [h]
  rw [eq,eq]
  fin_cases d <;> simp [Fin.sum_univ_succ,P,x,y,p _ e]

/-- One deterministic rule works at every interior root of Q. -/
theorem Passes.isolated (t : Passes Q) :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      ∀ σ : Law Bool, aeval (σ.p true) Q = 0 → IsolatedDraw σ σ 1 f := by
  obtain ⟨m,f,h⟩ := t.gate
  obtain ⟨_,r,s,v,l⟩ := selectors t.left t.right
  obtain ⟨y,b⟩ := isolate_of_pair v (Nat.lt_two_pow_self.le : m ≤ 2 ^ m) f
  exact ⟨_,y,fun σ z => b _ _ (l σ z) (h σ z)⟩

end Rati.Condensation.Law.BitPoly
