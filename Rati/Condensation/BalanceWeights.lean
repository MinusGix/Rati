/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WeightTransfer

/-!
# Equal-weight partitions with prescribed spare atoms

Set aside a family of atoms representing every possible rounding
error with bounded integer coefficients. Balance the other atoms
greedily, then restore the reserved atoms in corrected proportions.
-/

noncomputable section
namespace Rati.Condensation.Law.Allocation
open Function

variable {S D I : Type} [Fintype S] [Fintype D] [Fintype I]
    {w : S → ℤ} {H P : ℤ} {B : ℕ}
    {a : I → ℤ}

omit [Fintype S] [Fintype I] in
private theorem split [Finite S] {u : I → S} (i : Injective u) :
    ∃ (T : Type) (_ : Fintype T) (e : I ⊕ T ≃ S), ∀ x, e (.inl x) = u x := by
  classical
  let _ := Fintype.ofFinite S
  let T := {s : S // s ∉ Set.range u}
  let e := (Equiv.sumCongr (Equiv.ofInjective u i) (Equiv.refl T)).trans
    (Equiv.sumCompl (fun s => s ∈ Set.range u))
  exact ⟨T,inferInstance,e,fun _ => rfl⟩

theorem balance [Nonempty D] (p : 0 ≤ H) (h : ∀ s, 0 ≤ w s ∧ w s ≤ H)
    (t : ∑ s, w s = Fintype.card D * P) (r : Represents a B H)
    {u : I × Slots D B → S} (i : Injective u) (z : ∀ x, w (u x) = a x.1) :
    ∃ f : S → D, ∀ d, load w f d = P := by
  classical
  obtain ⟨T,_,e,g⟩ := split i
  let v := fun y => w (e (.inr y))
  let Q := P - (∑ i, a i) * reserve D B
  have l : ∑ y, v y = Fintype.card D * Q := by
    rw [← Equiv.sum_comp e w,Fintype.sum_sum_type] at t
    have m : ∑ x, w (e (.inl x)) = (∑ i, a i) * (Fintype.card D * reserve D B : ℤ) := by
      simp only [g,z,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,← Finset.sum_mul,mul_comm]
    rw [m] at t
    unfold v Q
    linarith only [t]
  obtain ⟨f,k⟩ := greedy (D := D) (w := v) (fun y => h _) p l
  have q : ∑ d, (Q - load v f d) = 0 := by
    rw [Finset.sum_sub_distrib,total_load,l,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      sub_self]
  obtain ⟨b,d⟩ := reassign r k q
  refine ⟨Sum.elim b f ∘ e.symm,fun y => ?_⟩
  rw [load_congr e,comp_assoc,Equiv.symm_comp_self,comp_id,load,Fintype.sum_sum_type]
  simp only [comp_apply,g,z,Sum.elim_inl,Sum.elim_inr]
  change load (a ∘ Prod.fst) b y + load v f y = P
  rw [d]
  unfold Q
  ring

end Rati.Condensation.Law.Allocation
