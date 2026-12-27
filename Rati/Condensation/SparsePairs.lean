/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A bounded number of comparisons per variable

On 8t vertices, hit all rectangles with sides of size at least 2t.
An initial list of 1024t edges hits all rectangles with sides of size
t. Discard the edges at the few vertices of excessive degree.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

abbrev Slot (t : ℕ) := Fin (8 * t)
abbrev Edges (t : ℕ) := Finset (Slot t × Slot t)

variable {t : ℕ}

def Hits (e : Edges t) (k : ℕ) : Prop :=
  ∀ a b : Finset (Slot t), k ≤ a.card → k ≤ b.card → ∃ u ∈ e, u.1 ∈ a ∧ u.2 ∈ b

private theorem count_lists (h : 0 < t) {N : ℕ}
    (a : (2 : ℕ) ^ 8 * 2 ^ 8 * 63 ^ N < 64 ^ N) :
    2 ^ (8*t) * 2 ^ (8*t) * (63 * t^2) ^ (N*t) < (8*t * (8*t)) ^ (N*t) := by
  rw [show 8*t * (8*t) = 64*t^2 by ring,mul_pow,mul_pow,← mul_assoc,
    pow_mul (2:ℕ),pow_mul (63:ℕ),pow_mul (64:ℕ),← mul_pow,← mul_pow]
  have z := Nat.pow_lt_pow_left (n := t) a h.ne'
  have u : 0 < (t^2)^(N*t) := Nat.pow_pos (Nat.pow_pos h)
  have w := Nat.mul_lt_mul_of_pos_right z u
  exact w

theorem sparse_edges (h : 0 < t) : ∃ e : Edges t, e.card ≤ 1024*t ∧ Hits e t := by
  classical
  let V := Slot t × Slot t
  let C := Finset (Slot t) × Finset (Slot t)
  let m := 1024*t
  let bad (c : C) : Finset (Fin m → V) :=
    univ.image (fun w : Fin m → ↥(c.1 ×ˢ c.2)ᶜ => fun i => (w i).val)
  let S : Finset C := univ.filter fun c => t ≤ c.1.card ∧ t ≤ c.2.card
  have k : (S.biUnion bad).card ≤ (2^(8*t)*2^(8*t)) * (63*t^2)^m := by
    have b : S.card ≤ 2^(8*t)*2^(8*t) := S.card_le_univ.trans_eq (by simp [C,Slot])
    refine le_trans (card_biUnion_le_card_mul S bad _ ?_) (Nat.mul_le_mul_right _ b)
    intro c a
    obtain ⟨l,r⟩ := (mem_filter.mp a).2
    unfold bad
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl,
      card_product,Fintype.card_prod,Fintype.card_fin]
    apply Nat.pow_le_pow_left
    rw [show 8*t * (8*t) = 64*t^2 by ring]
    have g : t^2 ≤ c.1.card * c.2.card := by rw [sq]; exact Nat.mul_le_mul l r
    omega
  have y : (S.biUnion bad).card < (univ : Finset (Fin m → V)).card := by
    simpa only [card_univ,V,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Slot,m]
      using k.trans_lt (count_lists h (N := 1024) (by decide +kernel))
  obtain ⟨w,_,v⟩ := exists_mem_notMem_of_card_lt_card y
  refine ⟨univ.image w,card_image_le.trans_eq (by simp [m]),fun a b l r => ?_⟩
  by_contra g
  have f (i) : w i ∈ (a ×ˢ b)ᶜ := mem_compl.mpr fun z =>
    g ⟨w i,mem_image_of_mem _ (mem_univ _),mem_product.mp z⟩
  exact v (mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,l,r⟩,
    mem_image.mpr ⟨fun i => ⟨w i,f i⟩,mem_univ _,rfl⟩⟩)

def degree (s : Edges t) (i : Slot t) :=
  ∑ u ∈ s, ((if u.1 = i then 1 else 0) + (if u.2 = i then 1 else 0) : ℕ)

theorem degree_sum (s : Edges t) : ∑ i, degree s i = 2 * s.card := by
  unfold degree
  rw [sum_comm]
  simp [sum_add_distrib,mul_comm]

theorem bounded_edges (h : 0 < t) :
    ∃ e : Edges t, Hits e (2*t) ∧ ∀ v, degree e v ≤ 2048 := by
  obtain ⟨s,l,u⟩ := sparse_edges h
  let B := univ.filter fun i => 2048 < degree s i
  let e := s.filter fun x => x.1 ∉ B ∧ x.2 ∉ B
  have c : B.card ≤ t := by
    have w := sum_le_sum (s := B) (f := fun _ => 2048)
      (g := degree s) fun i b => (mem_filter.mp b).2.le
    have y := w.trans (sum_le_sum_of_subset (subset_univ B))
    rw [degree_sum,sum_const] at y
    change B.card * 2048 ≤ _ at y
    omega
  refine ⟨e,fun a b p q => ?_,fun v => ?_⟩
  · obtain ⟨x,g,m,n⟩ := u (a \ B) (b \ B)
      (le_trans (by omega) (le_card_sdiff _ _)) (le_trans (by omega) (le_card_sdiff _ _))
    exact ⟨x,mem_filter.mpr ⟨g,(mem_sdiff.mp m).2,(mem_sdiff.mp n).2⟩,
      (mem_sdiff.mp m).1,(mem_sdiff.mp n).1⟩
  by_cases d : v ∈ B
  · have z : degree e v = 0 := by
      refine sum_eq_zero fun x k => ?_
      have w := (mem_filter.mp k).2
      simp [show x.1 ≠ v by rintro g; exact w.1 (g.symm ▸ d),
        show x.2 ≠ v by rintro g; exact w.2 (g.symm ▸ d)]
    exact z.trans_le (Nat.zero_le _)
  have z : degree s v ≤ 2048 := le_of_not_gt fun k => d (mem_filter.mpr ⟨mem_univ _,k⟩)
  exact (show degree e v ≤ degree s v from sum_le_sum_of_subset (filter_subset _ _)).trans z

end Rati.Condensation.Law.Marginal.Consensus
