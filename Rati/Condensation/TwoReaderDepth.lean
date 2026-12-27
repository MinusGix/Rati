/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderTurn

/-!
# A finite bound on complete conversations
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Transcript
open Function

variable {I J S T : Type} {s : I × J → S} {t : I × J → T} {d m : ℕ} {w : I × J}

def rows (s : I × J → S) (w : I × J) := {i | s w = s (i,w.2)}
def cols (s : I × J → S) (w : I × J) := {j | s w = s (w.1,j)}

/-- The number of rows plus the number of columns in a transcript class. -/
def size (s : I × J → S) (w : I × J) := (rows s w).ncard + (cols s w).ncard

theorem rectangle (h : Rectangular s) (w z : I × J) :
    s w = s z ↔ z.1 ∈ rows s w ∧ z.2 ∈ cols s w := by
  refine ⟨fun e => ⟨e.trans (h z w e.symm),h w z e⟩,?_⟩
  rintro ⟨a,b⟩
  change s w = s (z.1,w.2) at a
  change s w = s (w.1,z.2) at b
  exact a.trans (h (z.1,w.2) (w.1,z.2) (a.symm.trans b))

section
variable [Finite I] [Finite J]

theorem two_le (s : I × J → S) (w : I × J) : 2 ≤ size s w :=
  Nat.add_le_add ((Set.ncard_pos (Set.toFinite (rows s w))).mpr ⟨w.1,rfl⟩)
    ((Set.ncard_pos (Set.toFinite (cols s w))).mpr ⟨w.2,rfl⟩)

theorem size_le (s : I × J → S) (w : I × J) : size s w ≤ Nat.card I + Nat.card J :=
  Nat.add_le_add (Set.ncard_le_card _) (Set.ncard_le_card _)

/-- A genuine refinement of a rectangle removes a row or a column. -/
theorem size_lt (a : Rectangular s) (b : Rectangular t) (k : FactorsThrough t s)
    (h : ¬ Knows t s w) : size s w < size t w := by
  have l : rows s w ⊆ rows t w := fun _ e => k e
  have r : cols s w ⊆ cols t w := fun _ e => k e
  rcases l.eq_or_ssubset with e|p
  · have p : cols s w ⊂ cols t w := by
      refine ⟨r,fun rev => h ?_⟩
      intro z g
      obtain ⟨u,v⟩ := (rectangle b w z).mp g
      exact (rectangle a w z).mpr ⟨e.symm ▸ u,rev v⟩
    exact Nat.add_lt_add_of_le_of_lt (Set.ncard_le_ncard l) (Set.ncard_lt_ncard p)
  exact Nat.add_lt_add_of_lt_of_le (Set.ncard_lt_ncard p) (Set.ncard_le_ncard r)

/-- The next sender can distinguish something in every unfinished
class. The same side speaks across all classes. -/
def Ready (s : I × J → S) (t : I × J → T) :=
  (∀ w, ¬ Knows t s w → ¬ Silent s Prod.fst t w) ∨
  (∀ w, ¬ Knows t s w → ¬ Silent s Prod.snd t w)

private theorem drop {X : Type} (x : I × J → X) {k : ℕ}
    (g : Transcript m t) (h : Transcript (m + 1) (turn s x t))
    (bound : ∀ w, ¬ Knows t s w → size t w ≤ k + 1 + 2)
    (go : ∀ w, ¬ Knows t s w → ¬ Silent s x t w) (w : I × J)
    (u : ¬ Knows (turn s x t) s w) : size (turn s x t) w ≤ k + 2 := by
  have a : ¬ Knows t s w := fun e => u fun z r => e z (retains _ _ _ r)
  have b := size_lt h.rectangular g.rectangular (retains _ _ _) (go w a)
  have c := bound w a
  omega

/-- Once a side can start, alternate the senders. Each message
decreases the size of every class whose answer is still unknown. -/
theorem finish (f : Transcript d s) (k : ℕ) (g : Transcript m t) (h : FactorsThrough t s)
    (ready : Ready s t) (bound : ∀ w, ¬ Knows t s w → size t w ≤ k + 2) :
    Transcript (m+k) s := by
  induction k generalizing m T with
  | zero =>
    refine g.rename fun w z => ⟨fun e => h e,fun e => ?_⟩
    by_contra ne
    have u : ¬ Knows t s w := fun i => ne (i z e)
    have a := size_lt f.rectangular g.rectangular h u
    have b := bound w u
    have c := two_le s w
    omega
  | succ k ih =>
    rw [show m + (k + 1) = (m + 1) + k by omega]
    rcases ready with l|r
    · have a := g.announce_left s
      have e := from_target Prod.fst h
      exact ih a e (Or.inr fun w v j => v (finished f e (exhausted _ _ _ w) j))
        (drop Prod.fst g a bound l)
    have a := g.announce_right s
    have e := from_target Prod.snd h
    exact ih a e (Or.inl fun w v j => v (finished f e j (exhausted _ _ _ w)))
      (drop Prod.snd g a bound r)

/-- Any complete transcript on a finite product can be implemented
using at most the sum of the two alphabet sizes minus two messages.
No bound on the original conversation or the label set is needed. -/
theorem shorten (f : Transcript d s) : Transcript (Nat.card I + Nat.card J - 2) s := by
  let g := fun _ : I × J => ()
  have a : Transcript 0 g := .stop fun _ _ => rfl
  have h : FactorsThrough g s := fun _ _ _ => rfl
  have ready : Ready s g := by
    by_cases p : ∀ w, ¬ Knows g s w → ¬ Silent s Prod.fst g w
    · exact .inl p
    push Not at p
    obtain ⟨w,_,k⟩ := p
    right
    intro z v r
    exact v (finished f h (fun i _ => (k z rfl).symm.trans (k i rfl)) r)
  rw [← Nat.zero_add (Nat.card I + Nat.card J - 2)]
  apply finish f _ a h ready
  intro w _
  have b := size_le g w
  omega

end

end Rati.Condensation.TwoReader.Transcript
