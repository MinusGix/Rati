/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlShiftMarks
public import Rati.Physics.ControlShiftBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The whole dependence pattern under a controller state budget

For m requests and n symbols, 3 ≤ m ≤ n, write n+1+d for the available
number of controller states. The first n extra states grow a single
component from the beginning of the table. All cells then stay together
until d = (m−2)n. Each additional state frees an entire column, starting
again at the beginning, making each of its entries independent. At mn+1
states every table can be installed.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Shift

open Finset ControlFactors

variable {n d : ℕ} {Q : Type}

/-- Distribute a prescribed number of extra states over a set of rows. -/
private theorem fill (s : Finset Q) (k : ℕ) (h : k ≤ s.card * n) :
    ∃ w : Q → ℕ, (∀ q, w q ≤ n) ∧ (∑ q ∈ s, w q) = k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    simp only [card_empty, zero_mul, Nat.le_zero] at h
    exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp [h]⟩
  | @insert q s fresh ih =>
    rw [card_insert_of_notMem fresh, Nat.succ_mul] at h
    obtain ⟨w, good, total⟩ := ih (k - n) (by omega)
    let v (r) := if r = q then min k n else w r
    have same : (∑ p ∈ s, v p) = ∑ p ∈ s, w p :=
      sum_congr rfl fun r hr => ite_eq_right (show r ≠ q by rintro rfl; contradiction)
    refine ⟨v, fun r => ?_, ?_⟩
    · unfold v
      split
      · exact min_le_right _ _
      · exact good r
    · rw [sum_insert fresh, same, total, show v q = min k n by simp [v]]
      omega

variable [Fintype Q]

private theorem assign (q r t : Q) (qr : q ≠ r) (tq : t ≠ q) (tr : t ≠ r)
    (i : Fin n) (k : ℕ) (fits : k ≤ (Fintype.card Q - 3) * n) :
    ∃ w : Q → ℕ, w t = 0 ∧ w q = i.val + 1 ∧ w r = n ∧
      (∀ p, w p ≤ n) ∧ (∑ p, w p) = k + n + (i.val + 1) := by
  classical
  let s := ((univ.erase q).erase r).erase t
  have hr : r ∈ univ.erase q := mem_erase.mpr ⟨qr.symm, mem_univ _⟩
  have ht : t ∈ (univ.erase q).erase r :=
    mem_erase.mpr ⟨tr, mem_erase.mpr ⟨tq, mem_univ _⟩⟩
  have card : s.card = Fintype.card Q - 3 := by
    unfold s
    rw [card_erase_of_mem ht, card_erase_of_mem hr, card_erase_of_mem (mem_univ q),
      card_univ]
    omega
  obtain ⟨v, good, total⟩ := fill s k (by rwa [card])
  let w (p) := if p = q then i.val + 1 else if p = r then n else if p = t then 0 else v p
  have l : w q = i.val + 1 := by simp [w]
  have u : w r = n := by simp [w, qr.symm]
  have blank : w t = 0 := by simp [w, tq, tr]
  have same : (∑ p ∈ s, w p) = k := by
    rw [← total]
    apply sum_congr rfl
    intro p hp
    simp only [s, mem_erase] at hp
    simp [w, hp.1, hp.2.1, hp.2.2.1]
  refine ⟨w, blank, l, u, fun p => ?_, ?_⟩
  · unfold w
    split_ifs <;> first | omega | exact good _
  · rw [← sum_erase_add univ w (mem_univ q), ← sum_erase_add _ w hr,
      ← sum_erase_add _ w ht, l, u, blank, same, Nat.add_zero]

theorem family_iff_cost [Nontrivial (Fin n)] (x : Q × Fin n → Fin n) :
    x ∈ family n d Q ↔ cost (Function.curry x) ≤ n + 1 + d := by
  change (edits n).Installed step Prod.snd (Function.curry x) (Fin (n + 1 + d)) ↔ _
  rw [installed_iff_cost, Fintype.card_fin]

variable [Nontrivial (Fin n)] (low : n ≤ d) (many : 3 ≤ Fintype.card Q)
  (rich : Fintype.card Q ≤ n)

/-- How many early columns are fully free in the higher budget range. -/
def free (n m d : ℕ) := d - (m - 2) * n

include low many rich

private theorem joins_last {B : Set (Q × Fin n)} (cut : Cut (family n d Q) B)
    (q r : Q) (ne : q ≠ r) (i j : Fin n) (last : j.val + 1 = n)
    (late : free n (Fintype.card Q) d ≤ i.val) :
    (q, i) ∈ B ↔ (r, j) ∈ B := by
  obtain ⟨tags⟩ : Nonempty (Q ↪ Fin n) := by
    rwa [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
  obtain ⟨triple⟩ : Nonempty (Fin 3 ↪ Q) := by
    rwa [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
  obtain ⟨t, tq, tr⟩ := third triple q r
  let k := min (d - n) ((Fintype.card Q - 3) * n)
  obtain ⟨w, blank, l, u, fits, total⟩ := assign q r t ne tq tr i k (min_le_right _ _)
  have threshold : (Fintype.card Q - 2) * n = (Fintype.card Q - 3) * n + n := by
    rw [← Nat.succ_mul, show (Fintype.card Q - 3).succ = Fintype.card Q - 2 by omega]
  unfold free at late
  rw [threshold] at late
  apply marks_together tags t w blank fits cut q r i j l (u.trans last.symm)
  all_goals unfold k at total; omega

theorem late_together {B : Set (Q × Fin n)} (cut : Cut (family n d Q) B)
    (q r : Q) (i j : Fin n)
    (l : free n (Fintype.card Q) d ≤ i.val) (u : free n (Fintype.card Q) d ≤ j.val) :
    (q, i) ∈ B ↔ (r, j) ∈ B := by
  obtain ⟨triple⟩ : Nonempty (Fin 3 ↪ Q) := by
    rwa [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
  obtain ⟨t, tq, tr⟩ := third triple q r
  let p : Fin n := ⟨n - 1, by omega⟩
  have last : p.val + 1 = n := by dsimp [p]; omega
  exact (joins_last low many rich cut q t tq.symm i p last l).trans
    (joins_last low many rich cut r t tr.symm j p last u).symm

omit low rich in
private theorem free_cut {B : Set (Q × Fin n)}
    (all : ∀ q (i : Fin n), free n (Fintype.card Q) d ≤ i.val → (q, i) ∈ B) :
    Cut (family n d Q) B := by
  intro x hx y _
  have same (q : Q) (i : Fin n) (hi : free n (Fintype.card Q) d ≤ i.val) :
      x (q, i) = splice B x y (q, i) := (splice_inside (all q i hi)).symm
  by_cases z : free n (Fintype.card Q) d = 0
  · have eq : x = splice B x y := funext fun ⟨q, i⟩ => same q i (z ▸ Nat.zero_le _)
    exact eq ▸ hx
  · rw [family_iff_cost] at hx ⊢
    refine prefix_free (e := free n (Fintype.card Q) d) ?_ hx same
    have threshold : (Fintype.card Q - 1) * n = (Fintype.card Q - 2) * n + n := by
      rw [← Nat.succ_mul, show (Fintype.card Q - 2).succ = Fintype.card Q - 1 by omega]
    unfold free at *
    omega

/-- All cuts at budgets above the two-request threshold. Every cell in
the free prefix can be separated. The other cells form just one block. -/
theorem high_cut_iff (B : Set (Q × Fin n)) :
    Cut (family n d Q) B ↔
      ∀ q r (i j : Fin n), free n (Fintype.card Q) d ≤ i.val →
        free n (Fintype.card Q) d ≤ j.val → ((q, i) ∈ B ↔ (r, j) ∈ B) := by
  refine ⟨late_together low many rich, fun together => ?_⟩
  by_cases some : ∃ (q : Q) (i : Fin n), free n (Fintype.card Q) d ≤ i.val ∧ (q, i) ∈ B
  · obtain ⟨q, i, l, yes⟩ := some
    exact free_cut many (fun r j u => (together q r i j l u).mp yes)
  · push Not at some
    have cut : Cut (family n d Q) Bᶜ := free_cut many some
    simpa using cut.compl

end Rati.Physics.EditAction.Shift
