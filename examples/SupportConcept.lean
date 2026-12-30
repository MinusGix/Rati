module

public import Rati.Bridge.SupportConcept
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Group.Nat.Defs

/-! Keep only the empty-support bit for a single coefficient. -/

@[expose] public section

namespace SupportConceptExamples

open Rati.Bridge.SupportConcept
open Rati.Condensation.ContextLearning (future)

def bit {X : Type} [Zero X] (x : X) : Prop := x = 0

theorem naturals :
    Function.FactorsThrough (future (· + ·) (fun x : ℕ => x = 0)) bit ∧
      ¬ Function.Injective (bit (X := ℕ)) := by
  refine ⟨(no_cancellation bit (fun _ _ => Nat.add_eq_zero_iff)).mpr (fun _ _ h => h), ?_⟩
  intro h
  have : (1 : ℕ) = 2 := h (by simp [bit])
  contradiction

theorem integers :
    ¬ Function.FactorsThrough (future (· + ·) (fun x : ℤ => x = 0)) bit := by
  intro h
  have : (1 : ℤ) = 2 := (cancellation bit).mp h (by simp [bit])
  contradiction

end SupportConceptExamples
