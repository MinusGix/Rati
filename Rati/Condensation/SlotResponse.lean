/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SlotProducts
import Rati.Condensation.SourceInterpolation
import Rati.Condensation.GiantComponent

/-!
# A common mesh for all allowed product tests

Integer span and contraction commute. The denominator grows with
the number of slots, independently of the size of an expansion.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {I E D K V : Type} [Fintype I] [Fintype D] [Fintype E] [DecidableEq K]
    [Fintype V] [DecidableEq V] {κ : Law D} {σ : Law E} {P : Spectrum κ K}
    {N t L : ℕ} {ε : ℝ} {A : Set ℝ} {i : I → Aut} {u : V → I → ℂ}

theorem forms.grid (h : ∀ v x, x ∈ products A L → Mesh N (moment i (u v) x))
    {f : (V → I) → ℂ} (y : f ∈ forms A i (fun _ => L)) :
    Mesh (N ^ Fintype.card V) (response u f) := by
  unfold forms at y
  induction y using Submodule.span_induction with
  | mem f a =>
    obtain ⟨p,v,rfl⟩ := a
    unfold pureTerm
    rw [response_prod u (fun w j => act (i j) (p w))]
    simpa only [card_univ,moment] using Mesh.prod (s := univ) fun w _ => h w _ (v w)
  | zero =>
    simp only [response,Pi.zero_apply,mul_zero,sum_const_zero]
    exact Mesh.zero
  | add f g _ _ a b =>
    rw [show f + g = (fun x => f x + g x) from rfl,response_add]
    exact a.add b
  | smul a f _ b =>
    rw [show a • f = (fun x => (a:ℂ) * f x) by funext x; rw [Pi.smul_apply,zsmul_eq_mul],
      response_mul]
    exact Mesh.times _ b

theorem LocalBlock.slot_grid (B : LocalBlock σ P (products A L) N ε I)
    {f : (Slot t → I) → ℂ} (y : f ∈ forms A B.mark (fun _ => L))
    (w : Slot t → Fin B.size → E) :
    Mesh (N^(B.precision * 8 * t)) (response (B.u ∘ w) f) := by
  have h := forms.grid (u := B.u ∘ w) (fun v => B.grid (w v)) y
  rw [Fintype.card_fin,← pow_mul,← mul_assoc] at h
  exact h

end Rati.Condensation.Law.Marginal.Arithmetic
