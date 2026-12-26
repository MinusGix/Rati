/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelOptimal

/-!
# Equality for the complete code with separate messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}
  {A B : Type} [Finite A] [Finite B] (f : Bool × U → A) (g : Bool × V → B)

/-- For a whole-bit solution the opposite slot has no slack.
For balanced tests both private slots must be determined by the
shared transcript and the corresponding reader's report. -/
theorem records_iff (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (same : ∀ i j, a Finset.univ i = a Finset.univ j ↔ send f g (proj i) = send f g (proj j)) :
    let x := Axis.ofMask μ
    let y := Axis.ofMask ν
    let d := privateSurplus ρ (fun i => obs i ∘ proj) a
    worst ρ (fun i => obs i ∘ proj) a = value n ↔
      (n.p ≤ threshold.p ∧ (Bit x f ∨ Bit y g) ∧
        d false ≤ binEntropy n.p - charge n y x g ∧
        d true ≤ binEntropy n.p - charge n x y f) ∨
      (threshold.p ≤ n.p ∧ Tests x y f g (balanced n) (balanced n) ∧
        ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,obs i (proj w)))) := by
  intro x y d
  have c := sharedCosts_eq push same
  have bound := sharedCosts_le ρ dec
  rw [c] at bound
  have low : value n ≤ worst ρ (fun i => obs i ∘ proj) a :=
    available_lower (μ := μ) (ν := ν)
      ⟨E,inferInstance,ρ,proj,Y,a,push,dec,separate_of same,rfl⟩
  rw [le_antisymm_iff,and_iff_left low]
  have test := worst_le_iff ρ dec (value n)
  dsimp only at test
  rw [c] at test
  have nonneg (i) : 0 ≤ d i := surplus_nonneg ρ _ _ i
  have z (i) : d i = 0 ↔ Function.FactorsThrough (a {i})
      (fun w => (a Finset.univ w,obs i (proj w))) := surplus_zero ρ i
  constructor
  · intro le
    have slots := test.mp le
    rcases (table_iff n x y f g).mp (bound.trans (maxExcess_le.mp le)) with
      ⟨b,bit,_,_⟩|⟨b,h⟩
    · rw [first_cost,second_cost,before b] at slots
      exact .inl ⟨b,bit,slots.1,slots.2.1⟩
    rw [h.costs n x y,balanced_costs,after b] at slots
    simp only [sub_self] at slots
    refine .inr ⟨b,h,fun i => (z i).mp ?_⟩
    cases i
    · exact slots.1.antisymm (nonneg _)
    exact slots.2.1.antisymm (nonneg _)
  intro h
  apply test.mpr
  rcases h with ⟨b,h,l,r⟩|⟨b,h,k⟩
  · rw [first_cost,second_cost,bit_joint n x y h,before b,sub_zero]
    refine ⟨l,r,?_⟩
    change d false + d true ≤ _
    rcases h with u|v
    · linarith only [l,r,u.price n x y,charge_nonneg n y x g]
    linarith only [l,r,v.price n y x,charge_nonneg n x y f]
  rw [h.costs n x y,balanced_costs,after b]
  have e (i) : d i = 0 := (z i).mpr (k i)
  change d false ≤ _ ∧ d true ≤ _ ∧ d false + d true ≤ _
  simp [e]

end Rati.Condensation.NoisyParity.Masks.Parallel
