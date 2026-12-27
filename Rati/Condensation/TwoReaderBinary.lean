/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderReply

/-!
# Rectangular partitions with two columns
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Rectangular
open Function

variable {I J S : Type} {s : I × J → S}

/-- A row on which no reply is needed. -/
def Flat (s : I × J → S) (i : I) := ∀ j k, s (i,j) = s (i,k)

open Classical in
/-- Keep the old label on flat rows. On every other row just
ask for the column, pooling all questions together. -/
def ask (s : I × J → S) (w : I × J) : S ⊕ J :=
  if Flat s w.1 then .inl (s w) else .inr w.2

/-- Every row either ignores the column or distinguishes all columns. -/
def Resolves (s : I × J → S) := ∀ i, Flat s i ∨ Injective (fun j => s (i,j))

theorem small [Fintype J] (card : Fintype.card J ≤ 2) (s : I × J → S) :
    Resolves s := by
  obtain ⟨f⟩ : Nonempty (J ↪ Bool) :=
    Embedding.nonempty_of_card_le (by simpa using card)
  intro i
  by_cases h : Injective (fun j => s (i,j))
  · exact .inr h
  obtain ⟨j,k,e,ne⟩ := not_injective_iff.mp h
  have split (l : J) : l = j ∨ l = k := by
    have sep := f.injective.ne ne
    have b : f l = f j ∨ f l = f k := by
      revert sep
      cases f l <;> cases f j <;> cases f k <;> decide
    exact b.imp (fun h => f.injective h) (fun h => f.injective h)
  have a (l : J) : s (i,l) = s (i,k) := by
    rcases split l with rfl|rfl
    · exact e
    rfl
  exact .inl fun l m => (a l).trans (a m).symm

theorem ask_reply [Finite I] [Finite J] (s : I × J → S) : Transcript.Reply (ask s) := by
  classical
  rcases isEmpty_or_nonempty J with h|inst
  · exact Transcript.reply_of (fun _ => ()) (fun _ _ => ()) fun w _ => isEmptyElim w.2
  obtain ⟨j⟩ := inst
  let f := fun i => if Flat s i then some (s (i,j)) else none
  let g := fun a : Option S => fun k : J => if a.isSome then none else some k
  apply Transcript.reply_of f g
  rintro ⟨i,u⟩ ⟨k,v⟩
  by_cases a : Flat s i <;> by_cases b : Flat s k
  · simp [ask,f,g,a,b,a u j,b v j]
  all_goals simp [ask,f,g,a,b]

theorem flat_of_eq (h : Rectangular s) {w z : I × J} (e : s w = s z)
    (a : Flat s w.1) : Flat s z.1 := by
  have b (k : J) : s z = s (z.1,k) := h z (w.1,k) (e.symm.trans (a w.2 k))
  exact fun j k => (b j).symm.trans (b k)

/-- On a rectangular table the question and answer form a
coarsening of the target, provided every nonflat row resolves
the column. -/
theorem keeps (h : Rectangular s) (a : Resolves s) : FactorsThrough (ask s) s := by
  intro w z e
  have c : Flat s w.1 ↔ Flat s z.1 := ⟨h.flat_of_eq e,h.flat_of_eq e.symm⟩
  by_cases u : Flat s w.1
  · simp [ask,u,c.mp u,e]
  have col : w.2 = z.2 := ((a w.1).resolve_left u) (h w z e)
  simp [ask,u,mt c.mpr u,col]

/-- Each question class either retains its original label
or determines the column. -/
theorem cells (s : I × J → S) (w : I × J) :
    (∀ z, ask s z = ask s w → s z = s w) ∨ (∀ z, ask s z = ask s w → z.2 = w.2) := by
  by_cases a : Flat s w.1
  · left
    intro z e
    by_cases b : Flat s z.1
    · simpa [ask,a,b] using e
    simp [ask,a,b] at e
  right
  intro z e
  by_cases b : Flat s z.1
  · simp [ask,a,b] at e
  simpa [ask,a,b] using e

theorem read (s : I × J → S) : FactorsThrough s (fun w => (ask s w,w.1)) := by
  intro w z e
  obtain ⟨h,i⟩ := Prod.mk.inj e
  rcases cells s z with a|a
  · exact a w h
  exact congrArg s (Prod.ext i (a w h))

/-- A final message from the row reader reproduces the original
partition, even when the question and answer lose information. -/
theorem three [Finite I] [Finite J] (h : Rectangular s) (a : Resolves s) : Transcript 3 s := by
  rcases isEmpty_or_nonempty S with empty|inst
  · exact .stop fun w _ => isEmptyElim (s w)
  obtain ⟨f,e⟩ := (factorsThrough_iff s).mp (read s)
  refine .left (ask_reply s).transcript (fun t i => f (t,i)) fun w z =>
    ⟨fun p => ⟨h.keeps a p,?_⟩,fun p => ?_⟩
  · rw [e] at p
    exact p
  rw [e]
  exact p.2

theorem iff_three [Finite I] [Fintype J] (card : Fintype.card J ≤ 2) :
    Rectangular s ↔ Transcript 3 s :=
  ⟨fun h => h.three (small card s),Transcript.rectangular⟩

end Rati.Condensation.TwoReader.Rectangular
