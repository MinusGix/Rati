/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.VoteNoise
public import Rati.Condensation.TensorBounds
public import Rati.Condensation.SlotIndicator

/-!
# A common bound on a finite root system and its target values
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {A : ℝ} {D : Type} {t : ℕ}

structure Bounds (Q : ℤ[X]) (A : ℝ) : Prop extends Scale Q A where
  differences : ∀ i j, ‖point Q i - point Q j‖ ≤ A
  powers : ∀ i (k : Fin Q.natDegree), ‖point Q i ^ k.val‖ ≤ A

theorem bounds [Finite D] (q : Node Q → D → ℂ) :
    ∃ A, Bounds Q A ∧ ∀ i d, ‖q i d‖ ≤ A := by
  obtain ⟨L,a⟩ := Finite.bddAbove_range fun ij : Node Q × Node Q =>
    ‖point Q ij.1 - point Q ij.2‖
  obtain ⟨M,b⟩ := Finite.bddAbove_range fun ik : Node Q × Fin Q.natDegree =>
    ‖point Q ik.1 ^ ik.2.val‖
  obtain ⟨R,c⟩ := Finite.bddAbove_range fun id : Node Q × D => ‖q id.1 id.2‖
  let A := max (max 2 (max (Fintype.card (Node Q) : ℝ) (Fintype.card (Interior Q) : ℝ)))
    (max L (max M R))
  refine ⟨A,⟨⟨?_,?_,?_⟩,fun i j => ?_,fun i k => ?_⟩,fun i d => ?_⟩
  · exact le_max_of_le_left (le_max_left _ _)
  · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_left (a (Set.mem_range_self (i,j))))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left (b (Set.mem_range_self (i,k)))))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
      (c (Set.mem_range_self (i,d)))))

theorem Bounds.terms (s : Bounds Q A) (k : Powers Q t) (x : Config Q t) :
    ‖powerTerm k x‖ ≤ A ^ (8*t) :=
  pow_bound s.toScale.one le_rfl (fun v => point Q (x v) ^ (k v).val)
    (fun v => s.powers (x v) (k v))

end Rati.Condensation.Law.Marginal.Consensus
