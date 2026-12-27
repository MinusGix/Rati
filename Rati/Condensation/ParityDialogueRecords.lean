/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueExact

/-!
# All optimal shared and private records with one reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}
  {A B : Type} [Finite A] [Finite B] {f : Bool × U → A} {g : A → Bool × V → B}
  {t : ℝ × ℝ × ℝ}

/-- Once the feasible mark prices exhaust both singleton budgets,
the two private surpluses must vanish separately. -/
theorem records_iff (h : Binding n t) (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (same : ∀ w z, a Finset.univ w = a Finset.univ z ↔ talk f g (proj w) = talk f g (proj z)) :
    excesses ρ (fun i => obs i ∘ proj) a ≤ t ↔
      (∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, prices n q r ≤ t ∧
        Ordered (Axis.ofMask μ) (Axis.ofMask ν) (talk f g) q r) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,obs i (proj w))) := by
  have e := sharedCosts_eq push same
  constructor
  · intro c
    have ok := (exact_iff n _ _ _ _ h).mp ((Protocol.table_le push dec same).trans c)
    refine ⟨ok,fun i => (surplus_zero ρ (x := fun i => obs i ∘ proj) (a := a) i).mp ?_⟩
    obtain ⟨q,l,r,k,d,m⟩ := ok
    obtain ⟨x,y,_⟩ := h.spent l k d
    rw [excesses_eq ρ dec] at c
    simp only [e,m.costs n _ _,prices,x,y] at c
    refine le_antisymm ?_ (surplus_nonneg ρ _ _ i)
    cases i
    · exact le_of_add_le_add_left (c.1.trans_eq (add_zero _).symm)
    exact le_of_add_le_add_left (c.2.1.trans_eq (add_zero _).symm)
  rintro ⟨ok,d⟩
  rw [no_surplus ρ dec d,e]
  exact (exact_iff n _ _ _ _ h).mpr ok

/-- The two possible optimum rate patterns. At the switch both are
allowed. On each side of it only one remains. -/
def Wins (n : Noise) (q r : ℝ) :=
  (n.p ≤ switchNoise.p ∧ q = fullRate n ∧ r = 1) ∨
  (switchNoise.p ≤ n.p ∧ Pin n q r)

theorem Wins.iff {q r : ℝ} :
    Wins n q r ↔ q ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc (0 : ℝ) 1 ∧
      prices n q r ≤ (value n,value n,value n) := by
  constructor
  · intro h
    have a : q ∈ Icc (0 : ℝ) 1 ∧ r ∈ Icc (0 : ℝ) 1 := by
      rcases h with ⟨_,rfl,rfl⟩|⟨_,k⟩
      · exact ⟨Ioo_subset_Icc_self (full_unit n),right_mem_Icc.mpr zero_le_one⟩
      exact ⟨Ioo_subset_Icc_self k.first,Ioo_subset_Icc_self k.second⟩
    exact ⟨a.1,a.2,maxExcess_le.mp ((phase n a.1 a.2).mpr h).le⟩
  rintro ⟨a,b,c⟩
  exact (phase n a b).mp ((maxExcess_le.mpr c).antisymm (lower_marks n a b))

/-- Complete equality classification on every finite extension. -/
theorem optimal_records_iff (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a)
    (same : ∀ w z, a Finset.univ w = a Finset.univ z ↔ talk f g (proj w) = talk f g (proj z)) :
    worst ρ (fun i => obs i ∘ proj) a = value n ↔
      (∃ q r, Wins n q r ∧ Ordered (Axis.ofMask μ) (Axis.ofMask ν) (talk f g) q r) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,obs i (proj w))) := by
  have z : excesses ρ (fun i => obs i ∘ proj) a ∈ attainable n :=
    of_available n (μ := μ) (ν := ν)
      ⟨_,inferInstance,ρ,proj,_,a,push,dec,⟨A,B,inferInstance,inferInstance,f,g,same⟩,rfl⟩
  have l := (minimum n).2 (show maxExcess _ ∈ _ from ⟨_,z,rfl⟩)
  rw [worst_eq_maxExcess,le_antisymm_iff,and_iff_left l,maxExcess_le,
    records_iff (minimum_binding n) push dec same]
  simp only [Wins.iff,and_assoc]
  exact and_congr_left' (by
    constructor
    · rintro ⟨q,i,r,j,k,p⟩
      exact ⟨q,r,i,j,k,p⟩
    rintro ⟨q,r,i,j,k,p⟩
    exact ⟨q,i,r,j,k,p⟩)

end Rati.Condensation.NoisyParity.Masks.Dialogue
