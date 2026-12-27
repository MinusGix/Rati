/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductEstimates

/-!
# Arbitrary repeatable laws admit simultaneous product estimates

A single admissible divisor works for every order. If this divisor
is one the construction works in any base.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {D : Type} [Fintype D] {Q : ℤ[X]} {σ : Law Bool}
    {κ : Law D} {h : Bias Q (σ.p true)}

namespace Profiles

theorem product_grid (P : Profiles h κ) :
    ∃ g : ℕ, 0 < g ∧ IsCoprime Q (C (g:ℤ)) ∧
      ∀ N : ℕ, 1 < N → g ∣ N → ProductGrid σ κ P.law N := by
  obtain ⟨A,s,z⟩ := bounds P.q
  obtain ⟨L,v⟩ := P.comparison.robust
  let K := max L Q.natDegree
  obtain ⟨g,u,a,c⟩ := h.interpolate K s.toScale.accuracy_pos
  refine ⟨g,u,a,fun N n l => ?_⟩
  obtain ⟨B⟩ := c N n l
  obtain ⟨b,q⟩ := digit_budget s.toScale.pos n
  let C := max (8*2*B.size) ((b + B.precision*8)*2)
  refine ⟨C,fun r m => ?_⟩
  let W := fun w : Slot (2*r) → Input B.size =>
    mixture h.center (noise A) (B.u ∘ w)
  refine ⟨8*(2*r)*B.size,?_,fun x i => (W (blocks (2*r) B.size x) i).re,
    fun _ => (s.toScale.mixture_law B h.center _).weights,fun j k d => ?_⟩
  · rw [← mul_assoc,mul_right_comm]
    exact Nat.mul_le_mul_right _ (le_max_left _ _)
  have t : 0 < 2*r := by omega
  have e : j ≤ 2*r := by omega
  obtain ⟨G,o,y⟩ := v t e d
  let F := patch G (smooth h.center (noise A) (P.value d))
  have Np := Nat.zero_lt_of_lt n
  obtain ⟨R,rw',e'⟩ := s.rounding h B (le_max_right _ _) Np (q (2*r)) t
    (show 2*r ≤ 2*r from le_rfl) (o.mono (fun _ => le_max_left _ _))
    (F := F) (fun _ _ w => patch_eq w _ _)
  refine ⟨fun x => (response (B.u ∘ blocks (2*r) B.size x) R).re,
    fun x => (Radix.re (e' _).1).mono ?_,fun x => ?_,B.estimate h (fun x w => ?_)⟩
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  · let w := blocks (2*r) B.size x
    have g (i : Node Q) : ‖P.value d i‖ ≤ A^(2*r) :=
      pow_bound s.toScale.one e (fun k => P.q i (d k)) (fun _ => z _ _)
    have f := s.toScale.patched B h.center t g y w
    have f' := (Complex.abs_re_le_norm _).trans f
    rw [Complex.sub_re,P.mixed d] at f'
    exact (abs_sub_le _ (response (B.u ∘ w) F).re _).trans
      ((add_le_add (e' w).2 f').trans (half_error m))
  · rw [rw' _ _ w,y _ _ (w.near (by omega))]
    exact P.principal _

end Profiles

end Rati.Condensation.Law.Marginal.Consensus
