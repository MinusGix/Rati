/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskMoments
import Rati.Condensation.ParityOnset

/-!
# Compress a mask while preserving specified atoms

A hidden seed remains hidden. Use the three conditional surprises
from the private-mask reduction, evaluated on the product with that
seed. Only the left mask is reweighted.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

variable {U : Type} [Fintype U]

/-- Keep the probabilities of a designated list of outcomes fixed
while reducing the support. Passing to the image makes the inclusion
one-to-one even if an outcome was selected more than once. -/
theorem preserve (μ : Law U) (s : Finset U) (a b c : U → ℝ) :
    ∃ (A : Type) (_ : Fintype A) (τ : Law A) (e : A ↪ U),
      Fintype.card A ≤ s.card + 3 ∧ (∀ i ∈ s, τ.mass e i = μ.p i) ∧
      τ.p.expect (a ∘ e) = μ.p.expect a ∧ τ.p.expect (b ∘ e) = μ.p.expect b ∧
      τ.p.expect (c ∘ e) ≤ μ.p.expect c := by
  classical
  let g (j : s) (i : U) : ℝ := if i = j.val then 1 else 0
  obtain ⟨D,_,ρ,f,size,l,r,h,test⟩ := Private.select μ a b c g
  obtain ⟨τ,proj⟩ := ρ.to_range f
  let e : range f ↪ U := ⟨Subtype.val,Subtype.val_injective⟩
  have eq (k : U → ℝ) : τ.p.expect (k ∘ e) = ρ.p.expect (k ∘ f) :=
    (proj.expect (k ∘ e)).symm
  refine ⟨_,inferInstance,τ,e,(Fintype.card_range_le _).trans (by simpa using size),
    ?_,(eq _).trans l,(eq _).trans r,(eq _).trans_le h⟩
  intro i hi
  have t := (eq (g ⟨i,hi⟩)).trans (test ⟨i,hi⟩)
  simp only [ProbDist.expect,g,Function.comp_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at t
  rw [← t,Law.mass]

variable {V A K : Type} [Fintype V] [Fintype A] [Fintype K]

/-- Average over both bits, the other mask and a hidden encoder seed. -/
def givenAtom (n : Noise) (ν : Law V) (κ : Law K) (f : World U V × K → ℝ) (i : U) :=
  ∑ b : Bool, ∑ y : Bool × V, ∑ k : K,
    cell n b y.1 * ν.p y.2 * κ.p k * f (((b,i),y),k)

theorem regroup (n : Noise) (μ : Law U) (ν : Law V) (κ : Law K) (f : World U V × K → ℝ) :
    ((law n μ ν).prod κ).p.expect f = μ.p.expect (givenAtom n ν κ f) := by
  rw [ProbDist.expect,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_prod_type,
    ProbDist.expect,Finset.sum_comm]
  simp only [givenAtom,Finset.mul_sum,Law.prod_apply,law_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro k _
  ring

def lift (e : A → U) (w : World A V × K) : World U V × K :=
  (((w.1.1.1,e w.1.1.2),w.1.2),w.2)

def read (i : Bool) : World U V × K → (Bool × U) ⊕ (Bool × V) := obs i ∘ Prod.fst

theorem right (n : Noise) (μ : Law U) (ν : Law V) (κ : Law K) :
    let ρ := (law n μ ν).prod κ
    ρ.H (read true) = ((uniform Bool).prod ν).H id := by
  have h : (law n μ ν).Push ((uniform Bool).prod ν) Prod.snd := by
    intro y
    simp [right_mass,Law.prod_apply,uniform]
    ring
  dsimp only
  rw [read,((law n μ ν).prod_fst κ).H, ← h.H]
  apply Law.H_congr
  simp [obs]

/-- Keep any s.card mask masses unchanged. The freely reweighted
remainder requires at most three further outcomes. The original
encoder may still use hidden randomness. -/
theorem reduce_left (n : Noise) (μ : Law U) (ν : Law V) (s : Finset U) :
    ∃ (A : Type) (_ : Fintype A) (τ : Law A) (e : A ↪ U),
      Fintype.card A ≤ s.card + 3 ∧ (∀ i ∈ s, τ.mass e i = μ.p i) ∧
      fixedValue n τ ν ≤ fixedValue n μ ν := by
  obtain ⟨K,_,κ,S,f,_,_,price⟩ := seed_minimum (law n μ ν) obs
  rw [raw_worst] at price
  let ρ := (law n μ ν).prod κ
  let x := read (U := U) (V := V) (K := K)
  let a := ρ.charge f (x false)
  let b := ρ.charge f (x true)
  let c := ρ.charge (x true) f
  obtain ⟨A,_,τ,e,count,keep,l,r,t⟩ := preserve μ s
    (givenAtom n ν κ a) (givenAtom n ν κ b) (givenAtom n ν κ c)
  refine ⟨A,inferInstance,τ,e,count,keep,?_⟩
  let σ := (law n τ ν).prod κ
  let y := read (U := A) (V := V) (K := K)
  let p := lift (K := K) (V := V) e
  have change (g : World U V × K → ℝ)
      (h : τ.p.expect (givenAtom n ν κ g ∘ e) ≤ μ.p.expect (givenAtom n ν κ g)) :
      σ.p.expect (g ∘ p) ≤ ρ.p.expect g := by
    unfold σ ρ
    rw [regroup,regroup]
    exact h
  have check : objective σ y (f ∘ p) ≤ objective ρ x f := by
    refine Private.objective_le p f ?_ ?_ ?_ (change a l.le) (change b r.le) (change c t)
    · intro i w v same
      cases i
      · exact congrArg Sum.inl (congrArg (Prod.map id e) (Sum.inl.inj same))
      exact congrArg Sum.inr (Sum.inr.inj same)
    · refine Eq.trans (σ.H_congr (g := y true) ?_) ?_
      · intro w v
        simp [x,y,read,obs,lift,p]
      exact (right n τ ν κ).trans (right n μ ν κ).symm
    exact (info_reports ((law n τ ν).prod_fst κ)).trans_le
      (info_reports ((law n μ ν).prod_fst κ)).symm.le
  refine (fixed_le ((law n τ ν).prod_fst κ) (raw_decodes y (f ∘ p))).trans ?_
  exact (raw_worst σ y (f ∘ p)).trans_le (check.trans_eq price)

end Rati.Condensation.NoisyParity.Masks.Stability
