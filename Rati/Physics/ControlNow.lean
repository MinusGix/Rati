/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPast

/-!
# The alternatives at a particular moment

The imminent commands of a shared installation have one independent choice
per fresh, editable input row. Revisits are fixed by the past. This statement
concerns raw commands, before identifying any of their physical consequences.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {I M O S A : Type}
variable (P : Plant S O A) (C : Circuit M O A) (start : I → S) (now : I → ℕ)
  (protectedRows : Set (M × O))

def row (i : I) := localState P C (start i) (now i)

/-- The raw command to be sent at the next tick, as the code varies
subject to all past executions and protected entries. -/
def current : Set (I → A) :=
  {x | ∃ code, P.Variant C start now protectedRows code ∧
    ∀ i, output P (C.usingTable code) (start i) (now i) = x i}

private theorem next_output {code : Table M O A}
    (valid : P.Variant C start now protectedRows code) (i : I) :
    output P (C.usingTable code) (start i) (now i) =
      (code (P.row C start now i).1 (P.row C start now i).2).1 := by
  obtain ⟨s, m⟩ := valid.1.1 i _ le_rfl
  rw [output, localState, s, m]
  rfl

/-- A desired partial assignment need only pass singleton checks on fixed
rows and pair checks on shared inputs. -/
theorem fits_current (x : I → A) (D : Set I) :
    Fits (P.current C start now protectedRows) x D ↔
    (∀ i ∈ D, P.row C start now i ∈ P.locked C start now protectedRows →
      x i = output P C (start i) (now i)) ∧
    ∀ i ∈ D, ∀ j ∈ D, P.row C start now i = P.row C start now j → x i = x j := by
  constructor
  · rintro ⟨y, ⟨code, valid, run⟩, ok⟩
    have eq (i) (hi : i ∈ D) :
        x i = (code (P.row C start now i).1 (P.row C start now i).2).1 :=
      ((run i).trans (ok i hi)).symm.trans (P.next_output C start now protectedRows valid i)
    constructor
    · intro i hi pin
      exact (eq i hi).trans (congrArg Prod.fst ((P.variant_iff ..).mp valid _ _ pin))
    · intro i hi j hj same
      rw [eq i hi, eq j hj, same]
  · rintro ⟨fixed, same⟩
    have fill (m : M) (o : O) : ∃ a,
        ((m, o) ∈ P.locked C start now protectedRows → a = (C.tick m o).1) ∧
        ∀ i ∈ D, P.row C start now i = (m, o) → a = x i := by
      by_cases seen : ∃ i ∈ D, P.row C start now i = (m, o)
      · obtain ⟨i, hi, hrow⟩ := seen
        refine ⟨x i, fun pin => ?_, fun j hj eq => same i hi j hj (hrow.trans eq.symm)⟩
        have val : x i = (C.tick (P.row C start now i).1 (P.row C start now i).2).1 :=
          fixed i hi (hrow ▸ pin)
        rwa [hrow] at val
      · exact ⟨_, fun _ => rfl, fun i hi eq => (seen ⟨i, hi, eq⟩).elim⟩
    choose send pins acts using fill
    let code (m : M) (o : O) := (send m o, (C.tick m o).2)
    have valid := (P.variant_iff C start now protectedRows code).mpr fun m o pin =>
      Prod.ext (pins m o pin) rfl
    refine ⟨_, ⟨code, valid, fun _ => rfl⟩, fun i hi => ?_⟩
    rw [P.next_output C start now protectedRows valid i]
    exact acts _ _ i hi rfl

/-- No finiteness assumptions on the alphabet, register or set of trials. -/
theorem current_finiteCharacter :
    FiniteCharacter (P.current C start now protectedRows) := by
  classical
  intro x D bad
  rw [fits_current] at bad
  by_contra! all
  refine bad ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
  · have one := all {i} (by simpa)
    exact ((P.fits_current ..).mp one).1 i (Finset.mem_singleton_self _)
  · have pair := all {i, j} (by simp [Set.insert_subset_iff, hi, hj])
    exact ((P.fits_current ..).mp pair).2 i (by simp) j (by simp)

/-- A different immediate output is possible exactly at an unlocked row. -/
theorem can_change [Nontrivial A] (i : I) :
    (∃ x ∈ P.current C start now protectedRows, x i ≠ output P C (start i) (now i)) ↔
      P.row C start now i ∉ P.locked C start now protectedRows := by
  constructor
  · rintro ⟨x, hx, diff⟩ pin
    exact diff (((P.fits_current ..).mp (fits_univ.mpr hx)).1 i trivial pin)
  · intro free
    obtain ⟨a, diff⟩ := exists_ne (output P C (start i) (now i))
    have fits := (P.fits_current C start now protectedRows (fun _ => a) {i}).mpr
      ⟨by rintro j (rfl : j = i) pin; exact (free pin).elim, fun _ _ _ _ _ => rfl⟩
    obtain ⟨x, hx, ok⟩ := fits
    exact ⟨x, hx, by rw [ok i rfl]; exact diff⟩

theorem current_cut_iff [Nontrivial A] (B : Set I) :
    Cut (P.current C start now protectedRows) B ↔
      ∀ i ∈ B, ∀ j, P.row C start now i = P.row C start now j →
        P.row C start now i ∉ P.locked C start now protectedRows → j ∈ B := by
  classical
  have original : (fun i => output P C (start i) (now i)) ∈
      P.current C start now protectedRows :=
    ⟨C.tick, (P.variant_iff ..).mpr (fun _ _ _ => rfl), fun _ => rfl⟩
  have mem (x : I → A) (hx : x ∈ P.current C start now protectedRows) :=
    (P.fits_current ..).mp (fits_univ.mpr hx)
  constructor
  · intro cut i hi j eq free
    obtain ⟨x, hx, diff⟩ := (P.can_change C start now protectedRows i).mpr free
    by_contra hj
    have e := (mem _ (cut x hx _ original)).2 i trivial j trivial eq
    rw [splice_inside hi, splice_outside hj] at e
    exact diff (e.trans ((mem _ original).2 i trivial j trivial eq).symm)
  · intro closed x hx y hy
    rw [← fits_univ, fits_current]
    have pin (i) (fixed : P.row C start now i ∈ P.locked C start now protectedRows) :
        splice B x y i = output P C (start i) (now i) := by
      by_cases hi : i ∈ B
      · rw [splice_inside hi]; exact (mem x hx).1 i trivial fixed
      · rw [splice_outside hi]; exact (mem y hy).1 i trivial fixed
    refine ⟨fun i _ => pin i, fun i _ j _ eq => ?_⟩
    by_cases fixed : P.row C start now i ∈ P.locked C start now protectedRows
    · rw [pin i fixed, pin j (eq ▸ fixed)]
      exact (mem _ original).2 i trivial j trivial eq
    by_cases hi : i ∈ B
    · rw [splice_inside hi, splice_inside (closed i hi j eq fixed)]
      exact (mem x hx).2 i trivial j trivial eq
    · have hj : j ∉ B := fun hj => hi (closed j hj i eq.symm (eq ▸ fixed))
      rw [splice_outside hi, splice_outside hj]
      exact (mem y hy).2 i trivial j trivial eq

/-- The canonical partition. Locked occurrences are singletons even when
they ask for the same row, since neither one can be varied. -/
theorem current_block_iff [Nontrivial A] (i j : I) :
    j ∈ block (P.current C start now protectedRows) i ↔ i = j ∨
      P.row C start now i = P.row C start now j ∧
      P.row C start now i ∉ P.locked C start now protectedRows := by
  rw [block_iff (P.current_finiteCharacter C start now protectedRows)]
  simp only [current_cut_iff]
  constructor
  · intro h
    let B := {k | i = k ∨ P.row C start now i = P.row C start now k ∧
      P.row C start now i ∉ P.locked C start now protectedRows}
    refine (h B ?_).mp (.inl rfl)
    rintro k (rfl | ⟨eq, free⟩) l same editable
    · exact .inr ⟨same, editable⟩
    · exact .inr ⟨eq.trans same, free⟩
  · rintro (rfl | ⟨eq, free⟩) B closed
    · rfl
    · exact ⟨fun hi => closed i hi j eq free, fun hj => closed j hj i eq.symm (eq ▸ free)⟩

end Rati.Physics.Embedded.Plant
