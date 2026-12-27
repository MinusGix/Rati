/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitNecessary
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# A common polynomial for all biases handled by one rule
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set
variable {S : Set ℝ} {F Q : ℤ[X]}

/-- Every root fixed with zero derivative is a root of the integer gcd. -/
theorem fixed_gcd {p : ℝ} (a : aeval p F = p) (b : aeval p (derivative F) = 0) :
    aeval p (gcd (X - F) (derivative F)) = 0 := by
  have v : IsAlgebraic ℤ p := by
    refine ⟨X - F,fun e => ?_,by rw [map_sub,aeval_X,a,sub_self]⟩
    rw [← sub_eq_zero.mp e,derivative_X,map_one] at b
    exact one_ne_zero b
  obtain ⟨H,i,z⟩ := irreducible_root v
  have t : H ∣ X - F := int_dvd i z (by rw [map_sub,aeval_X,a,sub_self])
  obtain ⟨R,w⟩ := dvd_gcd t (int_dvd i z b)
  rw [w,map_mul,z,zero_mul]

private theorem trim (q : Q ≠ 0) (s : S ⊆ Ioo (0 : ℝ) 1)
    (z : ∀ p ∈ S, aeval p Q = 0) :
    ∃ H : ℤ[X], H ∣ Q ∧ eval 0 H ≠ 0 ∧ eval 1 H ≠ 0 ∧
      ∀ p ∈ S, aeval p H = 0 := by
  classical
  have t : ∃ d : ℕ, ∃ H : ℤ[X], H.natDegree = d ∧ H ∣ Q ∧ ∀ p ∈ S, aeval p H = 0 :=
    ⟨_,Q,rfl,dvd_rfl,z⟩
  obtain ⟨H,v,u,w⟩ := Nat.find_spec t
  have avoid (e : ℤ) (a : ∀ p ∈ S, p ≠ e) : eval e H ≠ 0 := by
    intro b
    obtain ⟨G,r⟩ := dvd_iff_isRoot.mpr (show IsRoot H e from b)
    have hg : G ∣ Q := dvd_trans (by rw [r]; exact dvd_mul_left _ _) u
    have c (p) (y : p ∈ S) : aeval p G = 0 := by
      have o := w p y
      rw [r,map_mul,map_sub,aeval_X,aeval_C,mul_eq_zero] at o
      exact o.resolve_left (sub_ne_zero.mpr (by simpa using a p y))
    have f := Nat.find_min' t ⟨G,rfl,hg,c⟩
    rw [r,natDegree_mul (X_sub_C_ne_zero e) (ne_zero_of_dvd_ne_zero q hg),natDegree_X_sub_C] at v
    omega
  exact ⟨H,u,avoid 0 (fun p l => by simpa using (s l).1.ne'),
    avoid 1 (fun p l => by simpa using (s l).2.ne),w⟩

/-- One polynomial tests a whole family, even if no irreducible
polynomial is specified in advance. -/
theorem common_polynomial (s : S ⊆ Ioo (0 : ℝ) 1)
    (h : ∀ p ∈ S, aeval p F = p ∧ aeval p (derivative F) = 0)
    (x : eval 0 F = 0 ∨ eval 0 F = 1) (y : eval 1 F = 0 ∨ eval 1 F = 1) :
    ∃ Q : ℤ[X], Passes Q ∧ ∀ p ∈ S, aeval p Q = 0 := by
  have e : gcd (X - F) (derivative F) ≠ 0 := by
    intro b
    have u := gcd_dvd_left (X - F) (derivative F)
    have v := gcd_dvd_right (X - F) (derivative F)
    rw [b,zero_dvd_iff] at u v
    rw [← sub_eq_zero.mp u,derivative_X] at v
    exact one_ne_zero v
  obtain ⟨Q,d,a,b,v⟩ := trim e s fun p l => fixed_gcd (h p l).1 (h p l).2
  exact ⟨Q,passes_of_dvd a b (d.trans (gcd_dvd_left _ _))
    (d.trans (gcd_dvd_right _ _)) x y,v⟩

end Rati.Condensation.Law.BitPoly
