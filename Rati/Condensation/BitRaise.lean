/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitOrderValue
import Mathlib.Tactic.Ring

/-!
# The obstruction to one more inspected position
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {Q P G : ℤ[X]} {p : ℝ} {r : ℕ}

/-- If P' = Q^r G, changing the representative without losing the
first r zeros changes G modulo Q by a multiple of (r+1) Q'. -/
def CanRaise (Q : ℤ[X]) (r : ℕ) (G : ℤ[X]) :=
  ∃ T : ℤ[X], Q ∣ G - C ((r:ℤ)+1) * derivative Q * T

theorem raise_identity (T : ℤ[X]) (b : derivative P = Q ^ r * G) :
    derivative (P - Q ^ (r+1) * T) =
      Q ^ r * (G - C ((r:ℤ)+1) * derivative Q * T - Q * derivative T) := by
  rw [map_sub,b,derivative_mul,derivative_pow_succ,pow_succ]
  ring

theorem raise_iff (i : Irreducible Q) (z : aeval p Q = 0)
    (b : derivative P = Q ^ r * G) :
    (∃ F, Contact p (aeval p P) (r+2) F) ↔ CanRaise Q r G := by
  have a := contact_of_slope z rfl (show Q ^ r ∣ derivative P from ⟨G,b⟩)
  have step (T : ℤ[X]) :
      Q ^ (r+1) ∣ derivative (P - Q ^ (r+1) * T) ↔
        Q ∣ G - C ((r:ℤ)+1) * derivative Q * T := by
    rw [raise_identity T b, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ i.ne_zero),
      dvd_sub_left (dvd_mul_right _ _)]
  constructor
  · rintro ⟨F,h⟩
    have t : Contact p (aeval p P) (r+1) F := (pow_dvd_pow _ (Nat.le_succ _)).trans h
    have u := a.sub t
    rw [sub_self] at u
    unfold Contact at u
    rw [C_0,sub_zero] at u
    obtain ⟨T,e⟩ := int_power i z u
    refine ⟨T,(step T).mp ?_⟩
    rw [← e, sub_sub_cancel]
    exact ((contact_iff i z).mp h).2
  rintro ⟨T,c⟩
  exact ⟨_, contact_of_slope z (by simp [z]) ((step T).mpr c)⟩

/-- A one-step test using any chosen representative of the current order. -/
theorem order_raise_iff (i : Irreducible Q) (z : aeval p Q = 0)
    (b : derivative P = Q ^ r * G) :
    OrderValue Q p (r+1) (aeval p P) ↔ PositiveValue Q p (aeval p P) ∧ CanRaise Q r G := by
  rw [order_value_iff i z,raise_iff i z b]

end Rati.Condensation.Law.BitPoly
