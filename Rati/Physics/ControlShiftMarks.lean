/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlShiftSplit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sparse transition tables give exact witnesses against independent cuts

Leave one row blank. Each other row may write a private symbol in a
single column. A mark in column j costs exactly j+1 additional states.
Positions in different rows add. Erasing either of two marks can make
an impossible table possible, forcing those cells into the same component.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Shift

open Finset ControlFactors

variable {n d : ℕ} {Q : Type} (tag : Q ↪ Fin n) (t : Q) (w : Q → ℕ)

/-- Position zero leaves the row blank. A positive position records a
mark, counted from one, with a symbol unique to that row. -/
def marks (q : Q) (i : Fin n) := if w q = i.val + 1 then tag q else tag t

variable [Fintype Q] (blank : w t = 0) (bound : ∀ q, w q ≤ n)

include blank bound

private theorem marks_width (i : ℕ) :
    width (marks tag t w) i = 1 + #{q | i < w q} := by
  classical
  let tail := fun q => (List.ofFn (marks tag t w q)).drop i
  let active : Finset Q := {q | i < w q}
  have unique (q) (hq : q ∈ active) (r) (eq : tail q = tail r) : q = r := by
    have gt : i < w q := mem_filter.mp hq |>.2
    have ne : tag q ≠ tag t := tag.injective.ne (fun e => by subst q; omega)
    let j : Fin n := ⟨w q - 1, by have := bound q; omega⟩
    have len : w q = j.val + 1 := by dsimp [j]; omega
    have same := (suffix_eq_iff (marks tag t w q) (marks tag t w r) i).mp eq j (by omega)
    unfold marks at same
    rw [ite_eq_left len] at same
    split at same
    · exact tag.injective same
    · contradiction
  have all : univ.image tail = insert (tail t) (active.image tail) := by
    ext v
    constructor
    · intro hv
      obtain ⟨q, _, rfl⟩ := mem_image.mp hv
      by_cases hi : i < w q
      · exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ q, hi⟩))
      · apply mem_insert.mpr
        left
        apply (suffix_eq_iff _ _ i).mpr
        intro j hj
        simp [marks, show w q ≠ j.val + 1 by omega]
    · intro hv
      rcases mem_insert.mp hv with eq | some
      · exact eq.symm ▸ mem_image_of_mem tail (mem_univ t)
      · exact image_mono tail (subset_univ _) some
  have fresh : tail t ∉ active.image tail := by
    intro mem
    obtain ⟨q, hq, eq⟩ := mem_image.mp mem
    have gt := (mem_filter.mp hq).2
    rw [unique q hq t eq, blank] at gt
    omega
  change (univ.image tail).card = 1 + active.card
  rw [all, card_insert_of_notMem fresh, card_image_of_injOn (fun q hq r _ => unique q hq r),
    Nat.add_comm]

theorem marks_cost : cost (marks tag t w) = n + 1 + ∑ q, w q := by
  unfold cost
  simp only [marks_width tag t w blank bound, sum_add_distrib, sum_const, card_range,
    show (n + 1) • (1 : ℕ) = n + 1 by simp, card_filter]
  rw [sum_comm]
  apply congrArg (n + 1 + ·)
  apply sum_congr rfl
  intro q _
  have eq : {i ∈ range (n + 1) | i < w q} = range (w q) := by
    ext i
    simp only [mem_filter, mem_range]
    have := bound q
    omega
  rw [← card_filter, eq, card_range]

variable [Nontrivial (Fin n)]

theorem marks_mem :
    Function.uncurry (marks tag t w) ∈ family n d Q ↔ (∑ q, w q) ≤ d := by
  change (edits n).Installed step Prod.snd (marks tag t w) (Fin (n + 1 + d)) ↔ _
  rw [installed_iff_cost, marks_cost tag t w blank bound, Fintype.card_fin, Nat.add_le_add_iff_left]

open scoped Classical in
private theorem erase_mark (q : Q) (small : (∑ p, w p) ≤ d + w q) :
    Function.uncurry (marks tag t (fun p => if p = q then 0 else w p)) ∈ family n d Q := by
  let v (p : Q) := if p = q then 0 else w p
  have l : v t = 0 := by simp [v, blank]
  have u (r) : v r ≤ n := by
    unfold v
    split
    · exact Nat.zero_le _
    · exact bound _
  apply (marks_mem tag t v l u).mpr
  have eq : (∑ p, v p) + w q = ∑ p, w p := by
    rw [← sum_erase _ (a := q) (show v q = 0 by simp [v]),
      ← sum_erase_add univ w (mem_univ q)]
    exact congrArg (· + w q) (sum_congr rfl fun p hp => ite_eq_right (mem_erase.mp hp).1)
  omega

include tag in
/-- Only the two indicated marks need to be essential. The other rows
can be used to consume an arbitrary part of the register. -/
theorem marks_together {B : Set (Q × Fin n)} (cut : Cut (family n d Q) B)
    (q r : Q) (i j : Fin n) (atQ : w q = i.val + 1) (atR : w r = j.val + 1)
    (large : d < ∑ p, w p) (l : (∑ p, w p) ≤ d + w q) (u : (∑ p, w p) ≤ d + w r) :
    (q, i) ∈ B ↔ (r, j) ∈ B := by
  classical
  have forbid {C : Set (Q × Fin n)} (use : Cut (family n d Q) C)
      (inside : (q, i) ∈ C) (outside : (r, j) ∉ C) : False := by
    have ok := use _ (erase_mark tag t w blank bound r u) _
      (erase_mark tag t w blank bound q l)
    apply not_le.mpr large
    apply (marks_mem tag t w blank bound).mp
    convert ok using 1
    funext ⟨p, a⟩
    by_cases mem : (p, a) ∈ C
    · rw [splice_inside mem]
      by_cases eq : p = r
      · subst p
        have ne : j.val ≠ a.val := fun e => outside (Fin.ext e.symm ▸ mem)
        simp [marks, atR, ne]
      · simp [marks, eq]
    · rw [splice_outside mem]
      by_cases eq : p = q
      · subst p
        have ne : i.val ≠ a.val := fun e => mem (Fin.ext e ▸ inside)
        simp [marks, atQ, ne]
      · simp [marks, eq]
  exact ⟨fun l => by_contra (forbid cut l),
    fun r => by_contra fun l => forbid cut.compl l (fun out => out r)⟩

end Rati.Physics.EditAction.Shift
