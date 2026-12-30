/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.BitComposition

/-!
# Charging each call in a list traversal

An input of size n has at most n entries. A body of cost p is called
with the retained context and one entry at a time. Internal time is at
most n p(n), and all outputs together occupy at most 1 + n (p(n)+1).
-/

@[expose] public section

namespace Rati.LogicalInduction.BitCost

open Clock

variable {α β γ : Type} [Packed α] [Packed β] [Packed γ]

omit [Packed α] in
theorem map_le {l : List α} {f : α → β} {b : ℕ}
    (h : ∀ i ∈ l, size (f i) ≤ b) : size (l.map f) ≤ l.length * (b+1) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have := h x List.mem_cons_self
    rw [List.map_cons, size_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

omit [Packed α] in
theorem work_le {l : List α} {f : α → ℕ} {b : ℕ}
    (h : ∀ i ∈ l, f i ≤ b) : (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have := h x List.mem_cons_self
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
    omega

namespace Fast

theorem each {f : α × β → γ} (h : Fast f) :
    Fast (fun x : α × List β => x.2.map (fun a => f (x.1,a))) := by
  obtain ⟨e, p, a⟩ := h
  have small (x : α) (l : List β) (i : β) (hi : i ∈ l) : size (x,i) ≤ size (x,l) := by
    simp only [size_pair]
    have := member_le hi
    omega
  have len (x : α) (l : List β) : l.length ≤ size (x,l) := by
    rw [size_pair]
    have := length_le l
    omega
  refine of_exec (.each e) (plus (times arg (plus p (num 1))) (num 1)) (times arg p) ?_ ?_
  · rintro ⟨x, l⟩
    have b (i : β) (hi : i ∈ l) : size (f (x,i)) ≤ p.atSize (size (x,l)) :=
      (a.size_le _).trans (p.mono (small x l i hi))
    exact (map_le (f := fun i => f (x,i)) b).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (len x l)) 1)
  · rintro ⟨x, l⟩
    let g (i : β) := (e.exec (pack (x,i))).2
    have b (i : β) (hi : i ∈ l) : g i ≤ p.atSize (size (x,l)) :=
      (a.time _).trans (p.mono (small x l i hi))
    refine ⟨_, (work_le b).trans (Nat.mul_le_mul_right _ (len x l)), ?_⟩
    have he (i : β) : (e.exec (.pair (pack x) (pack i))).1 = pack (f (x,i)) := a.out (x,i)
    simp only [Code.exec, pack_pair, pack_list, Cell.first, Cell.second, Cell.items_list,
      List.map_map, Function.comp_def, he]
    rfl

theorem map {l : α → List β} {f : α × β → γ} (hl : Fast l) (hf : Fast f) :
    Fast (fun x => (l x).map fun i => f (x,i)) := hf.each.comp (id.pair hl)

theorem map' {l : α → List β} {f : β → γ} (hl : Fast l) (hf : Fast f) :
    Fast (fun x => (l x).map f) := hl.map (hf.comp snd)

end Fast

end Rati.LogicalInduction.BitCost
