/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.CommonPart
public import Rati.Physics.DecisionMemory

/-! # Decisions and value translation across views -/

@[expose] public section

namespace Rati.Condensation

open Rati.Physics

variable {I E : Type} {X : I → Type} (obs : (i : I) → E → X i) (A : Finset I)

/-- The reader may also see a query-dependent observation and have ties.
The same stored record must be recoverable separately by each observer. -/
theorem common_record [Nonempty E] {Q O D : Type} (T : DecisionTask Q E O D) :
    T.Works (part obs A) ↔ ∃ (M : Type) (f : E → M), T.Works f ∧
      ∀ i ∈ A, Function.FactorsThrough f (obs i) := by
  constructor
  · exact fun hw => ⟨_, _, hw, fun _ hi => visible obs A hi⟩
  · rintro ⟨M, f, ⟨read, works⟩, hf⟩
    have : Nonempty M := Nonempty.map f inferInstance
    obtain ⟨decode, rfl⟩ := (Function.factorsThrough_iff _).mp ((universal obs A f).mpr hf)
    exact ⟨fun m => read (decode m), works⟩

/-- A score translates exactly to all interfaces iff every path preserves it.
The codomain may itself be a full table of values indexed by interventions. -/
theorem translate_iff {V : Type} [Nonempty V] (u : E → V) :
    (∀ i ∈ A, ∃ v : X i → V, u = v ∘ obs i) ↔
      ∀ x y, Linked obs A x y → u x = u y := by
  simp_rw [← Function.factorsThrough_iff]
  rw [← universal]
  simp only [Function.FactorsThrough, part_eq_iff]

/-- Factoring through a common bundle transports the score to another
representation. Values on unreachable codes need not be unique. -/
theorem transport {M N V : Type} [Nonempty V] {c : E → M} {d : E → N}
    (recover : Function.FactorsThrough c d) (v : M → V) :
    ∃ u : N → V, ∀ x, u (d x) = v (c x) := by
  have hf : Function.FactorsThrough (v ∘ c) d := fun _ _ he => congrArg v (recover he)
  obtain ⟨u, hu⟩ := (Function.factorsThrough_iff _).mp hf
  exact ⟨u, fun x => (congrFun hu x).symm⟩

end Rati.Condensation
