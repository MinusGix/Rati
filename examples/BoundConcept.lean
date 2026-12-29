import Rati.Bridge.BoundConcept

/-! A term can be tested for containment in another term's set of leaves. -/

namespace BoundConceptExamples

open Rati.Bridge.BoundConcept
open Rati.Condensation.ContextLearning (future)

inductive Term
  | leaf (b : Bool)
  | join (x y : Term)

open Term

def leaves : Term → Set Bool
  | leaf b => {b}
  | join x y => leaves x ∪ leaves y

def bound (x z : Term) := leaves x ⊆ leaves z

theorem rule : Rule bound join := fun _ _ _ => Set.union_subset_iff

theorem sufficient : Function.FactorsThrough (future (step join) (row bound)) leaves :=
  (rule.answers_iff_future leaves).mp ⟨fun s z => s ⊆ leaves z, fun _ _ => Iff.rfl⟩

def p := leaf false
def q := leaf true

/-- The syntax tree gains a branch, but every future bound test agrees. -/
theorem merged :
    join p p ≠ p ∧ row bound (join p p) = row bound p := by
  exact ⟨by unfold p; nofun, rule.idem p⟩

/-- A new label really changes the answers. -/
theorem distinct : row bound (join p q) ≠ row bound p := by
  intro eq
  have h : bound (join p q) p := (iff_of_eq (congrFun eq p)).mpr (Set.Subset.refl _)
  have bad : true ∈ leaves p := h (by simp [leaves, p, q])
  simp [p, leaves] at bad

/-- Both inputs point to the proposed bound. The bound points to everything,
but a false input cannot reach a false target. -/
theorem missing_transitivity :
    Hints (fun x z : Bool => x ∨ z) (fun _ _ => true) ∧
    ¬ Rule (fun x z : Bool => x ∨ z) (fun _ _ => true) := by
  refine ⟨⟨fun _ _ => Or.inr rfl, fun _ _ => Or.inr rfl,
    fun _ _ _ _ _ => Or.inl rfl⟩, fun law => ?_⟩
  simpa using law false false false

/-- With no reflexive outputs the behavioral rule need not give injections. -/
theorem missing_reflexivity :
    Rule (fun _ _ : Bool => False) (fun _ _ => true) ∧
    ¬ Hints (fun _ _ : Bool => False) (fun _ _ => true) :=
  ⟨fun _ _ _ => iff_of_false id (fun h => h.1), fun hints => hints.left false false⟩

end BoundConceptExamples
