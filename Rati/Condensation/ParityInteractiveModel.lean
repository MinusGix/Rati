/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderTranscript
import Rati.Condensation.ParityDialogueModel
import Rati.Condensation.ParityMarked

/-!
# A finite public conversation with the full transcript retained
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority TwoReader

variable {U V E S T : Type} {d k : ℕ} {proj : E → World U V} {s : E → S}

/-- Each of the two readers can speak repeatedly. A label of the
shared record is the complete transcript, up to renaming. -/
def Public (d : ℕ) (proj : E → World U V) (s : E → S) : Prop :=
  ∃ (T : Type) (f : World U V → T), Transcript d f ∧
    ∀ w z, s w = s z ↔ f (proj w) = f (proj z)

def protocol (d : ℕ) : Protocol where
  accepts := Public d
  rename := by
    rintro _ _ _ _ _ _ _ _ ⟨T,f,h,k⟩ l
    exact ⟨T,f,h,fun w z => (l w z).trans (k w z)⟩

theorem Public.mono (h : Public d proj s) (le : d ≤ k) : Public k proj s := by
  obtain ⟨T,f,h,e⟩ := h
  exact ⟨T,f,h.mono le,e⟩

theorem exchange (h : Dialogue.Exchange proj s) : Public 2 proj s := by
  obtain ⟨A,B,_,_,f,g,e⟩ := h
  exact ⟨_,_,Transcript.exchange (s := Dialogue.talk f g) f g (fun _ _ => Iff.rfl),e⟩

/-- Any two aligned tests can be conducted with one question and a reply. -/
theorem marked {I J : Type} [Fintype I] [Fintype J] {x : Axis I} {y : Axis J}
    {f : I × J → T} {q r : ℝ} (h : Local.Marked x y f q r) : Transcript 2 f := by
  obtain ⟨u,v,_,same⟩ := h
  exact Transcript.exchange u (fun a j => !a && v j) same

/-- One message in either direction can also be sent simultaneously
with a constant message from the other side. -/
theorem Public.single [Finite U] [Finite V] (h : Public d proj s) (small : d ≤ 1) :
    Parallel.Separate proj s := by
  obtain ⟨T,f,h,e⟩ := h
  rcases isEmpty_or_nonempty T with empty|inst
  · exact Parallel.separate_of (f := fun _ => ()) (g := fun _ => ())
      fun w _ => isEmptyElim (f (proj w))
  rcases (h.mono small).one with l|r
  · obtain ⟨g,rfl⟩ := (Function.factorsThrough_iff f).mp l
    exact Parallel.separate_of (f := g) (g := fun _ => ()) (by simpa [Parallel.send] using e)
  obtain ⟨g,rfl⟩ := (Function.factorsThrough_iff f).mp r
  exact Parallel.separate_of (g := g) (f := fun _ => ()) (by simpa [Parallel.send] using e)

end Rati.Condensation.NoisyParity.Masks.Interactive
