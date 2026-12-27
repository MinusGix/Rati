/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitLift

/-!
# A derivative test for an individual probability
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set
variable {p y : ℝ} {Q H : ℤ[X]}

/-- One representative of the value is stationary at p and has
the required signs at its conjugates. -/
def FlatValue (Q : ℤ[X]) (p y : ℝ) :=
  ∃ H : ℤ[X], aeval p H = y ∧ aeval p (derivative H) = 0 ∧
    (H ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1, aeval t Q = 0 → 0 < aeval t H)

theorem FlatValue.positive (h : FlatValue Q p y) : PositiveValue Q p y := by
  obtain ⟨F,v,_,c⟩ := h
  exact ⟨F,v,c⟩

/-- Given any representative H, the slope can be corrected exactly
when H'(p) is an integer polynomial multiple of Q'(p). -/
theorem flat_value_iff (i : Irreducible Q) (z : aeval p Q = 0) (e : aeval p H = y) :
    FlatValue Q p y ↔ PositiveValue Q p y ∧
      ∃ G : ℤ[X], aeval p (derivative H) = aeval p G * aeval p (derivative Q) := by
  constructor
  · intro a
    refine ⟨a.positive,?_⟩
    obtain ⟨F,v,t,_⟩ := a
    obtain ⟨G,w⟩ := int_dvd i z (show aeval p (H - F) = 0 by rw [map_sub,v,e,sub_self])
    have g := congrArg (fun A => aeval p (derivative A)) w
    simp only [map_sub,t,sub_zero,derivative_mul,map_mul,map_add,z,zero_mul,add_zero]
      at g
    exact ⟨G,g.trans (mul_comm _ _)⟩
  rintro ⟨⟨P,b,h⟩,G,v⟩
  by_cases w : P = 0
  · exact ⟨P,b,by simp [w],h⟩
  refine ⟨H - G * Q,by rw [map_sub,map_mul,e,z,mul_zero,sub_zero],?_,?_⟩
  · simp [derivative_mul,z,v]
  intro _ t l u
  have a := transfer_zero i z (show aeval p (H - P) = 0 by rw [map_sub,e,b,sub_self]) u
  rw [map_sub,sub_eq_zero] at a
  rw [map_sub,map_mul,u,mul_zero,sub_zero,a]
  exact h w _ l u

theorem FlatValue.of_unique (a : aeval p H = y) (b : aeval p (derivative H) = 0)
    (l : 0 ≤ y) (u : ∀ t ∈ Ioo (0 : ℝ) 1, aeval t Q = 0 → t = p) :
    FlatValue Q p y := by
  rcases l.eq_or_lt with rfl|v
  · exact ⟨0,map_zero _,by simp,fun h => (h rfl).elim⟩
  exact ⟨H,a,b,fun _ t w k => by rw [u t w k,a]; exact v⟩

end Rati.Condensation.Law.BitPoly
