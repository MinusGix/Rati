/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderTranscript

/-!
# Two messages in either order
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Transcript
open Function

variable {I J S T : Type} {s : I × J → S} {t : I × J → T}

/-- One message from the first reader followed by one from the second. -/
def Reply (s : I × J → S) :=
  ∃ (A B : Type) (_ : Finite A) (_ : Finite B) (f : I → A) (g : A → J → B),
    ∀ w z, s w = s z ↔
      (f w.1, g (f w.1) w.2) = (f z.1, g (f z.1) z.2)

variable [Finite I] [Finite J]

/-- Labels may be restricted to values actually used on the input table. -/
theorem reply_of {A B : Type} (f : I → A) (g : A → J → B)
    (h : ∀ w z, s w = s z ↔
      (f w.1, g (f w.1) w.2) = (f z.1, g (f z.1) z.2)) :
    Reply s := by
  let b := fun w : I × J => g (f w.1) w.2
  let r := fun (a : Set.range f) (j : J) =>
    (⟨g a.val j,by
      obtain ⟨i,e⟩ := a.property
      exact ⟨(i,j),congrArg (fun t => g t j) e⟩⟩ : Set.range b)
  exact ⟨Set.range f,Set.range b,inferInstance,inferInstance,Set.rangeFactorization f,r,
    fun w z => by rw [h]; simp [r,Set.rangeFactorization]⟩

omit [Finite I] [Finite J] in
theorem Reply.transcript (h : Reply s) : Transcript 2 s := by
  obtain ⟨A,B,_,_,f,g,e⟩ := h
  exact exchange f g e

private theorem final_right {A : Type} (m : Transcript 1 t) (g : T → J → A)
    (e : ∀ w z, s w = s z ↔ t w = t z ∧ g (t w) w.2 = g (t z) z.2) :
    Reply s := by
  rcases isEmpty_or_nonempty T with empty|inst
  · exact reply_of (fun _ => ()) (fun _ _ => ()) fun w _ => isEmptyElim (t w)
  rcases m.one with l|r
  · obtain ⟨f,rfl⟩ := (factorsThrough_iff _).mp l
    exact reply_of f g (by simpa using e)
  obtain ⟨f,rfl⟩ := (factorsThrough_iff _).mp r
  exact reply_of (fun _ => ()) (fun _ j => (f j,g (f j) j)) (by simpa using e)

/-- The speakers in the definition are unrestricted, so the first
two messages could even come from the same reader. -/
theorem two : Transcript 2 s ↔ Reply s ∨ Reply (s ∘ Prod.swap) := by
  constructor
  · intro h
    cases h with
    | stop k =>
      exact .inl (reply_of (fun _ => ()) (fun _ _ => ()) (fun w z => iff_of_true (k w z) rfl))
    | left m f e => exact .inr (final_right m.swap f fun w z => e _ _)
    | right m g e => exact .inl (final_right m g e)
  rintro (h|h)
  · exact h.transcript
  exact h.transcript.swap

end Rati.Condensation.TwoReader.Transcript
