/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlShiftFull

/-!
# Computing the canonical decomposition with no program enumeration

Given just the dimensions and the controller state budget, label each
cell of a table of requested transition laws. At most n requests for n
symbols are allowed in this result. Equal labels mean exactly membership
in the same minimal-conflict component. A table can be installed if and
only if each of its labelled pieces can be installed in isolation.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Shift

open ControlFactors

inductive Piece (Q : Type) (n : ℕ)
  | cell (q : Q) (j : Fin n)
  | column (j : Fin n)
  | common
  deriving DecidableEq, Repr

variable {Q : Type} {n d : ℕ} [Fintype Q]

/-- The controller has n+1+d states. The symbol and column types are
both Fin n. No inspecting transition tables or listing subsets of cells. -/
def label (d : ℕ) (p : Q × Fin n) : Piece Q n :=
  if Fintype.card Q ≤ 2 then
    if p.2.val < d then .cell p.1 p.2 else .column p.2
  else if d ≤ n then
    if p.2.val < d then .common else .column p.2
  else
    if p.2.val < free n (Fintype.card Q) d then .cell p.1 p.2 else .common

variable [Nontrivial (Fin n)]

private theorem small_iff (few : Fintype.card Q ≤ 2) (x : Q × Fin n → Fin n) :
    x ∈ family n d Q ↔ ∀ q r (j : Fin n), d ≤ j.val → x (q, j) = x (r, j) := by
  rw [family_iff_cost]
  constructor
  · intro paid q r j late
    by_contra diff
    have h := cost_lower (Function.curry x) (q := q) (r := r) (j := j) diff
    omega
  · intro agree
    have le := cost_upper (Function.curry x) (min_le_right d n)
      (fun i => (width_le _ i).trans few) (fun q r j h => agree q r j (by omega))
    omega

private theorem small_cut (few : Fintype.card Q ≤ 2) (B : Set (Q × Fin n)) :
    Cut (family n d Q) B ↔ ∀ q r (i : Fin n), d ≤ i.val → ((q, i) ∈ B ↔ (r, i) ∈ B) := by
  constructor
  · intro cut q r i hi
    exact tail_cut (by omega) cut q r i hi
  · intro late x hx y hy
    rw [small_iff few] at hx hy ⊢
    intro q r i hi
    by_cases h : (q, i) ∈ B
    · rw [splice_inside h, splice_inside ((late q r i hi).mp h), hx q r i hi]
    · rw [splice_outside h, splice_outside (mt (late q r i hi).mpr h), hy q r i hi]

variable (rich : Fintype.card Q ≤ n)
include rich

/-- The independent cuts are exactly the unions of pieces. -/
theorem cut_iff_label (d : ℕ) (B : Set (Q × Fin n)) :
    Cut (family n d Q) B ↔ ∀ p r, label d p = label d r → (p ∈ B ↔ r ∈ B) := by
  by_cases few : Fintype.card Q ≤ 2
  · rw [small_cut few]
    simp only [label, ite_eq_left few]
    constructor
    · rintro late ⟨q, i⟩ ⟨r, j⟩ eq
      dsimp only at eq
      split_ifs at eq
      · cases eq; rfl
      · cases eq; exact late _ _ _ (by omega)
    · intro same q r i hi
      apply same
      simp [hi.not_gt]
  have many : 3 ≤ Fintype.card Q := by omega
  by_cases low : d ≤ n
  · obtain ⟨triple⟩ : Nonempty (Fin 3 ↪ Q) := by
      rwa [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
    rw [many_cut_iff low triple (by omega)]
    simp only [label, ite_eq_right few, ite_eq_left low]
    constructor
    · rintro ⟨late, early⟩ ⟨q, i⟩ ⟨r, j⟩ eq
      dsimp only at eq
      split_ifs at eq
      · exact early q r i j (by omega) (by omega)
      · cases eq; exact late _ _ _ (by omega)
    · intro same
      exact ⟨fun q r i hi => same _ _ (by simp [hi.not_gt]),
        fun q r i j l h => same _ _ (by simp [l, h])⟩
  · rw [high_cut_iff (by omega) many rich]
    simp only [label, ite_eq_right few, ite_eq_right low]
    constructor
    · rintro late ⟨q, i⟩ ⟨r, j⟩ eq
      dsimp only at eq
      split_ifs at eq
      · cases eq; rfl
      · exact late q r i j (by omega) (by omega)
    · intro same q r i j l h
      exact same _ _ (by simp [l.not_gt, h.not_gt])

/-- Constant-time comparison after the dimensions are supplied. -/
theorem block_iff_label (d : ℕ) (p r : Q × Fin n) :
    r ∈ block (family n d Q) p ↔ label d p = label d r := by
  rw [block_iff (finiteCharacter_of_finite _)]
  constructor
  · intro h
    have cut : Cut (family n d Q) {u | label d p = label d u} :=
      (cut_iff_label rich d _).mpr fun _ _ eq => by simp [eq]
    exact (h _ cut).mp rfl
  · exact fun same _ cut => (cut_iff_label rich _ _).mp cut p r same

/-- Although the local certificates can use different tables, they can
all be combined within the *same* controller budget. -/
theorem installed_iff_pieces (d : ℕ) (f : Q → Fin n → Fin n) :
    (edits n).Installed step Prod.snd f (Fin (n + 1 + d)) ↔
      ∀ p : Q × Fin n, Fits (family n d Q) (Function.uncurry f) {r | label d p = label d r} := by
  have live : (family n d Q).Nonempty := by
    refine ⟨fun p => p.2, (family_iff_cost _).mpr ?_⟩
    let g : Q → Fin n → Fin n := fun _ => id
    have le : cost g ≤ n + 1 + 0 :=
      cost_upper g (Nat.zero_le n) (fun i => ((width_one_iff _ i).mpr
        (fun _ _ _ _ => rfl)).trans (by decide)) (fun _ _ _ _ => rfl)
    exact le.trans (by omega)
  change Function.uncurry f ∈ family n d Q ↔ _
  rw [mem_iff_blocks (finiteCharacter_of_finite _) live]
  have eq (p : Q × Fin n) :
      block (family n d Q) p = {r | label d p = label d r} :=
    Set.ext (block_iff_label rich d p)
  simp only [eq]

end Rati.Physics.EditAction.Shift
