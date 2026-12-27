/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.TensorBounds

/-!
# A bounded degree per slot gives a linear precision budget

Only separate degrees enter the denominator. There is no bound
on the size of the integer coefficients.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {V : Type} [Fintype V] [DecidableEq V] {t K N : ℕ} {ε : ℝ}

theorem Block.response_grid (B : Block Q K N ε) {F : (V → Node Q) → ℂ}
    (g : Box (point Q) (fun _ => K) F) (w : V → Input B.size) :
    Mesh (N^(B.precision * Fintype.card V)) (response (B.u ∘ w) F) := by
  induction g with
  | @term a k h =>
    unfold monomial
    rw [response_mul,response_prod _ (fun v i => point Q i ^ k v),pow_mul]
    refine Mesh.times _ ?_
    simpa only [card_univ,moment,comp_apply] using Mesh.prod (s := univ)
      (fun v _ => B.grid (w v) (k v) (h v))
  | add _ _ h f => rw [response_add]; exact h.add f

theorem Block.slot_grid (B : Block Q K N ε) {F : (Slot t → Node Q) → ℂ}
    (g : Box (point Q) (fun _ => K) F) (w : Slot t → Input B.size) :
    Mesh (N^(B.precision * 8 * t)) (response (B.u ∘ w) F) := by
  simpa only [Fintype.card_fin,mul_assoc] using B.response_grid g w

theorem tensor_bound {I : Type} {A : ℝ} (u : Slot t → I → ℂ)
    (l : ∀ v i, ‖u v i‖ ≤ A) (y : Slot t → I) : ‖tensor u y‖ ≤ A^(8*t) := by
  rw [tensor,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => l v (y v))).trans ?_
  rw [prod_const,card_univ,Fintype.card_fin]

end Rati.Condensation.Law.Marginal.Consensus
