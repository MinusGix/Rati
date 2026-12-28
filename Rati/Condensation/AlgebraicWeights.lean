/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SourceField
import Rati.Condensation.AlgebraicEvents
import Rati.Condensation.FiniteSubfield

/-!
# The number field of algebraic weight expressions

Adjoin the algebraic members of the integer weight ring, even
when some of the weights themselves are transcendental. The
resulting field lies in a finite type rational algebra.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E : Type} [Fintype E] {σ : Law E} {x : ℝ}

def algebraicField (σ : Law E) : Subfield ℝ :=
  Subfield.closure {x | x ∈ sourceRing σ ∧ IsAlgebraic ℚ x}

theorem algebraicField_mem (m : x ∈ sourceRing σ) (a : IsAlgebraic ℚ x) :
    x ∈ algebraicField σ := Subfield.subset_closure ⟨m,a⟩

theorem sourceField_le (σ : Law E) : sourceField σ ≤ algebraicField σ := by
  apply Subfield.closure_le.mpr
  rintro x ⟨m,c⟩
  exact algebraicField_mem m (Compares.algebraic (q := fun _ : Unit => x) (σ := σ) c ())

theorem algebraicField_spec (f : x ∈ algebraicField σ) :
    x ∈ Algebra.adjoin ℚ (Set.range σ.p.prob) ∧ IsAlgebraic ℚ x := by
  let A := Algebra.adjoin ℚ (Set.range σ.p.prob)
  have l : sourceRing σ ≤ A.toSubring := Subring.closure_le.mpr Algebra.subset_adjoin
  induction f using Subfield.closure_induction with
  | mem y h => exact ⟨l h.1,h.2⟩
  | one => exact ⟨one_mem A,isAlgebraic_one⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1,a.2.add b.2⟩
  | neg _ _ a => exact ⟨neg_mem a.1,a.2.neg⟩
  | inv y _ a => exact ⟨A.inv_mem_of_algebraic (x := ⟨y,a.1⟩) a.2,a.2.inv⟩
  | mul _ _ _ _ a b => exact ⟨mul_mem a.1 b.1,a.2.mul b.2⟩

theorem algebraicField_iff (m : x ∈ sourceRing σ) :
    x ∈ algebraicField σ ↔ IsAlgebraic ℚ x :=
  ⟨fun f => (algebraicField_spec f).2,algebraicField_mem m⟩

instance (σ : Law E) : FiniteDimensional ℚ (algebraicField σ) :=
  Jet.finite_subfield (Set.finite_range σ.p.prob) fun h => (algebraicField_spec h).1

end Rati.Condensation.Law.Marginal.Arithmetic
