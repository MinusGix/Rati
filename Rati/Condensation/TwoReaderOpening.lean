/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderTranscript

/-!
# A nontrivial conversation retains a Boolean question by its first active sender
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Transcript
open Function

variable {I J S T : Type} {s : I × J → S} {t : I × J → T} {d : ℕ}

/-- A binary grouping of the first nonconstant message. -/
def Opens (s : I × J → S) : Prop :=
  ∃ f : I → Bool, Surjective f ∧ FactorsThrough (f ∘ Prod.fst) s

theorem Opens.inherit (o : Opens s) (h : FactorsThrough s t) : Opens t := by
  obtain ⟨f,a,b⟩ := o
  exact ⟨f,a,fun {_ _} e => b (h e)⟩

theorem opens_of_local (a : FactorsThrough s Prod.fst) (ne : ¬ ∀ w z, s w = s z) :
    Opens s := by
  classical
  push Not at ne
  obtain ⟨w,z,k⟩ := ne
  refine ⟨fun i => decide (s (i,w.2) = s w),?_,?_⟩
  · rintro (_|_)
    · exact ⟨z.1,decide_eq_false (by rw [show s (z.1,w.2) = s z from a rfl]; exact k.symm)⟩
    · exact ⟨w.1,decide_eq_true rfl⟩
  intro u v e
  simp only [comp_apply,show s (u.1,w.2) = s u from a rfl,
    show s (v.1,w.2) = s v from a rfl,e]

/-- Leading constant messages can be skipped, regardless of the
alphabet sizes, later turns or transcript relabelings. -/
theorem opening (h : Transcript d s) :
    (∀ w z, s w = s z) ∨ Opens s ∨ Opens (s ∘ Prod.swap) := by
  induction h with
  | stop e => exact .inl e
  | @left _ _ _ _ s t _ f m ih =>
    by_cases c : ∀ w z, t w = t z
    · exact .inl c
    right
    rcases ih with e|l|r
    · exact .inl (opens_of_local (fun {u v} a =>
        (m _ _).mpr ⟨e u v,by rw [e u v,a]⟩) c)
    · exact .inl (l.inherit fun {_ _} a => ((m _ _).mp a).1)
    exact .inr (r.inherit fun {_ _} a => ((m _ _).mp a).1)
  | @right _ _ _ _ s t _ g m ih =>
    by_cases c : ∀ w z, t w = t z
    · exact .inl c
    right
    rcases ih with e|l|r
    · refine .inr (opens_of_local ?_ (fun q => c fun w z => q w.swap z.swap))
      intro u v a
      exact (m _ _).mpr ⟨e _ _,by rw [e u.swap v.swap]; exact congrArg _ a⟩
    · exact .inl (l.inherit fun {_ _} a => ((m _ _).mp a).1)
    exact .inr (r.inherit fun {_ _} a => ((m _ _).mp a).1)

end Rati.Condensation.TwoReader.Transcript
