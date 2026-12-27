/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.EdgeForm
public import Mathlib.Analysis.Complex.Basic

/-!
# A product of disjoint differences vanishing near every constant

Away from all t-error balls we can greedily find r+1 disjoint
unequal pairs when 2r ≤ t. The product of their differences kills
every assignment with at most r exceptions, and costs degree one
in each slot.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {I : Type} {t : ℕ} {x : Slot t → I}

def Tolerates (r : ℕ) (y : Slot t → I) (i : I) :=
  ∃ S : Finset (Slot t), S.card ≤ r ∧ ∀ v ∉ S, y v = i

theorem Tolerates.near {r : ℕ} {i : I} (a : Tolerates r x i) (l : r ≤ t) : Near x i := by
  obtain ⟨s,h,w⟩ := a
  exact ⟨s,h.trans l,w⟩

theorem different (l : 0 < t) (b : ¬ ∃ i, Near x i) {A : Finset (Slot t)} (s : A.card ≤ t) :
    ∃ i ∉ A, ∃ j ∉ A, x i ≠ x j := by
  obtain ⟨i,_,h⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := univ)
    (by rw [card_univ,Fintype.card_fin]; omega)
  by_contra! k
  exact b ⟨x i,A,s,fun j g => k j g i h⟩

variable {z : I → ℂ} {L : ℝ}

theorem difference (i j : Slot t) :
    Box z (fun v => if v = i ∨ v = j then 1 else 0)
      (fun y => z (y i) - z (y j)) := by
  apply Box.sub
  · exact (PairForm.slot _).mono fun v => by dsimp; split_ifs <;> grind
  · exact (PairForm.slot _).mono fun v => by dsimp; split_ifs <;> grind

private theorem exclude_aux (l : 0 < t) (b : ¬ ∃ i, Near x i)
    (u : Injective z) (d : ∀ i j, ‖z i - z j‖ ≤ L) (a : 0 ≤ L)
    (n : ℕ) (A : Finset (Slot t)) (c : A.card + 2 * n ≤ t + 2) :
    ∃ f : (Slot t → I) → ℂ, Box z (fun v => if v ∈ A then 0 else 1) f ∧ f x ≠ 0 ∧
      (∀ y, ‖f y‖ ≤ L^n) ∧
      ∀ y i (S : Finset (Slot t)), S.card < n → (∀ v ∉ A, v ∉ S → y v = i) → f y = 0 := by
  induction n generalizing A with
  | zero => exact ⟨_,Box.one,one_ne_zero,by simp,fun _ _ _ g => (Nat.not_lt_zero _ g).elim⟩
  | succ n ih =>
    obtain ⟨i,h,j,g,e⟩ := different l b (A := A) (by omega)
    let B := insert i (insert j A)
    have p : B.card ≤ A.card + 2 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
    obtain ⟨f,v,m,q,r⟩ := ih B (by omega)
    refine ⟨fun y => (z (y i) - z (y j)) * f y,((difference _ _).mul v).mono ?_,
      mul_ne_zero (sub_ne_zero.mpr (u.ne e)) m,fun y => ?_,fun y w S o k => ?_⟩
    · intro y
      simp only [B,mem_insert]
      split_ifs <;> simp_all only [not_or] <;> first | omega | grind
    · rw [norm_mul,pow_succ']
      exact mul_le_mul (d _ _) (q _) (norm_nonneg _) a
    · change (z (y i) - z (y j)) * f y = 0
      by_cases z : y i = y j
      · rw [z,sub_self,zero_mul]
      have p : ∃ v ∈ S, v = i ∨ v = j := by
        by_contra! a
        exact z ((k i h (fun c => (a i c).1 rfl)).trans
          (k j g (fun c => (a j c).2 rfl)).symm)
      obtain ⟨v,m,w'⟩ := p
      rw [r y w (S.erase v) (by rw [card_erase_of_mem m]; have := card_pos.mpr ⟨v,m⟩; omega),
        mul_zero]
      intro t a p
      simp only [B,mem_insert,not_or] at a
      exact k t a.2.2 (fun q => p (mem_erase.mpr ⟨by grind,q⟩))

theorem vanisher (l : 0 < t) (b : ¬ ∃ i, Near x i)
    (u : Injective z) (d : ∀ i j, ‖z i - z j‖ ≤ L) (a : 0 ≤ L)
    {r : ℕ} (c : 2 * r ≤ t) :
    ∃ f : (Slot t → I) → ℂ, Box z (fun _ => 1) f ∧ f x ≠ 0 ∧
      (∀ y, ‖f y‖ ≤ L^(r+1)) ∧ ∀ y i, Tolerates r y i → f y = 0 := by
  obtain ⟨f,v,h,w,m⟩ := exclude_aux l b u d a (r+1) ∅ (by rw [card_empty]; omega)
  refine ⟨f,by simpa only [notMem_empty,↓reduceIte] using v,h,w,fun y i k => ?_⟩
  obtain ⟨S,z,g⟩ := k
  exact m y i S (Nat.lt_succ_of_le z) (fun j _ => g j)

end Rati.Condensation.Law.Marginal.Consensus
