/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LetterProjection
import Rati.Condensation.BitOrthogonal

/-!
# One separate input block for each variable

A single choice of blocks works for all scores and all orders
simultaneously. Products of the scores add their orders.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function Rati.Learning

open BitPoly
variable {E : Type} [Fintype E] {σ : Law E} {n m : ℕ}

def Separate (σ : Law E) (s : Finset E) (b : E → Fin m → Fin n) :=
  ∀ (k : E → ℕ) (u : E → (Fin m → E) → ℝ), (∀ i ∈ s, OrthogonalBelow σ (k i) (u i)) →
    OrthogonalBelow σ (∑ i ∈ s, k i) (fun w => ∏ i ∈ s, u i (w ∘ b i))

theorem blocks (σ : Law E) (m : ℕ) (s : Finset E) :
    ∃ n : ℕ, ∃ b : E → Fin m → Fin n, Separate σ s b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨m,fun _ => id,fun k u _ => ?_⟩
    rw [sum_empty]
    exact fun _ l => (Nat.not_lt_zero _ l).elim
  | @insert i s e ih =>
    obtain ⟨n,b,h⟩ := ih
    let d (j : E) := if j = i then firstBlock m n else lastBlock m n ∘ b j
    refine ⟨m+n,d,fun k u a => ?_⟩
    rw [sum_insert e]
    have l := (a i (mem_insert_self _ _)).blocks
      (h k u (fun j r => a j (mem_insert_of_mem r)))
    convert l using 1
    funext w
    rw [prod_insert e]
    simp only [d,ite_true]
    refine congrArg (_ * ·) (prod_congr rfl fun j r => ?_)
    simp [show j ≠ i from ne_of_mem_of_not_mem r e,comp_assoc]

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
