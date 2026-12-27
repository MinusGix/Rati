/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderTranscript

/-!
# The common part as a public message
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Transcript
open Function

variable {E S T X A : Type}

/-- The desired final label and the sender's observation. -/
def views (s : E → S) (x : E → X) : Bool → E → S ⊕ X
  | false => Sum.inl ∘ s
  | true => Sum.inr ∘ x

/-- Everything about the target that can be sent given the current
public record and this sender's input. -/
def turn (s : E → S) (x : E → X) (t : E → T) :=
  sharedPart (views s x) Finset.univ t

/-- The class at w already determines a. -/
def Knows (t : E → T) (a : E → A) (w : E) := ∀ z, t w = t z → a w = a z

/-- No more of s can be announced locally in this class. -/
def Silent (s : E → S) (x : E → X) (t : E → T) (w : E) := Knows t (turn s x t) w

variable {s : E → S} {x : E → X} {t : E → T} {w : E} {a : E → A}

theorem retains (s : E → S) (x : E → X) (t : E → T) :
    FactorsThrough t (turn s x t) := sharedPart_reads _ _ t

theorem from_sender (s : E → S) (x : E → X) (t : E → T) :
    FactorsThrough (turn s x t) (fun w => (t w, x w)) := by
  intro w z h
  obtain ⟨e,k⟩ := Prod.mk.inj h
  exact sharedPart_visible (views s x) _ t (Finset.mem_univ true)
    (Prod.ext e (congrArg Sum.inr k))

theorem from_target (x : E → X) (h : FactorsThrough t s) :
    FactorsThrough (turn s x t) s := by
  intro w z e
  exact sharedPart_visible (views s x) _ t (Finset.mem_univ false)
    (Prod.ext (h e) (congrArg Sum.inl e))

theorem maximal (u : FactorsThrough a s) (v : FactorsThrough a (fun w => (t w, x w))) :
    FactorsThrough a (turn s x t) := by
  apply (universal _ _ _).mpr
  rintro (_|_) _ i j e
  · exact u (Sum.inl.inj (Prod.mk.inj e).2)
  exact v (Prod.ext (Prod.mk.inj e).1 (Sum.inr.inj (Prod.mk.inj e).2))

/-- The sender cannot make a second distinction by speaking again. -/
theorem exhausted (s : E → S) (x : E → X) (t : E → T) (w : E) :
    Silent s x (turn s x t) w := by
  intro z h
  rw [turn,turn,sharedPart_idem]
  exact h

/-- Local version of maximality. A function computable on the
current class can be set to a constant outside the class. -/
theorem Silent.knows (sil : Silent s x t w) (h : FactorsThrough t s)
    (u : FactorsThrough a s)
    (v : ∀ i j, t w = t i → t w = t j → x i = x j → a i = a j) :
    Knows t a w := by
  let b := fun z => t w = t z ∧ a w = a z
  have k : FactorsThrough b s := fun _ _ e => by unfold b; rw [h e,u e]
  have l : FactorsThrough b (fun z => (t z,x z)) := by
    intro i j e
    obtain ⟨g,p⟩ := Prod.mk.inj e
    by_cases eq : t w = t i
    · unfold b
      rw [g,v i j eq (eq.trans g) p]
    simp [b,eq,show t w ≠ t j from fun r => eq (r.trans g.symm)]
  intro z e
  have r : b w = b z := maximal k l (sil z e)
  exact (r.mp ⟨rfl,rfl⟩).2

variable {I J : Type} {f : I × J → S} {g : I × J → T} {d : ℕ} {u : I × J}

private theorem prefix_known (h : FactorsThrough g f)
    (l : Silent f Prod.fst g u) (r : Silent f Prod.snd g u)
    {a : I × J → A} (m : Transcript d a) (k : FactorsThrough a f) :
    Knows g a u := by
  induction m with
  | stop c => exact fun z _ => c _ _
  | left _ b e ih =>
    have prev := ih fun _ _ q => ((e _ _).mp (k q)).1
    apply l.knows h k
    intro i j p q a
    have z := (prev i p).symm.trans (prev j q)
    exact (e i j).mpr ⟨z,by rw [z,a]⟩
  | right _ b e ih =>
    have prev := ih fun _ _ q => ((e _ _).mp (k q)).1
    apply r.knows h k
    intro i j p q a
    have z := (prev i p).symm.trans (prev j q)
    exact (e i j).mpr ⟨z,by rw [z,a]⟩

/-- If both senders are silent, even a conversation of arbitrary
finite length can make no further distinction in this class. -/
theorem finished (m : Transcript d f) (h : FactorsThrough g f)
    (l : Silent f Prod.fst g u) (r : Silent f Prod.snd g u) :
    Knows g f u :=
  prefix_known h l r m (fun _ _ e => e)

theorem announce_left (m : Transcript d g) (f : I × J → S) :
    Transcript (d+1) (turn f Prod.fst g) := by
  obtain ⟨b,e⟩ := (factorsThrough_iff _).mp (from_sender f Prod.fst g)
  refine .left m (fun t i => b (t,i)) fun w z => ⟨fun h => ⟨retains _ _ _ h,?_⟩,fun h => ?_⟩
  · rw [e] at h
    exact h
  rw [e]
  exact h.2

theorem announce_right (m : Transcript d g) (f : I × J → S) :
    Transcript (d+1) (turn f Prod.snd g) := by
  obtain ⟨b,e⟩ := (factorsThrough_iff _).mp (from_sender f Prod.snd g)
  refine .right m (fun t j => b (t,j)) fun w z => ⟨fun h => ⟨retains _ _ _ h,?_⟩,fun h => ?_⟩
  · rw [e] at h
    exact h
  rw [e]
  exact h.2

end Rati.Condensation.TwoReader.Transcript
