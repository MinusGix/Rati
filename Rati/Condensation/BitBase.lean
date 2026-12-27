/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitTest
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.Ring

/-!
# The denominator base of a bit bias
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {p : ℝ} {Q : ℤ[X]} {N q : ℕ}

/-- The gcd of the nonconstant coefficients. -/
def base (Q : ℤ[X]) : ℕ := Q.divX.content.natAbs

theorem base_dvd_iff : q ∣ base Q ↔ ∀ j : ℕ, 0 < j → (q : ℤ) ∣ Q.coeff j := by
  have h : q ∣ base Q ↔ (q : ℤ) ∣ Q.divX.content := by
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast,base]
  rw [h,dvd_content_iff_C_dvd,C_dvd_iff_dvd_coeff]
  simp only [coeff_divX]
  exact ⟨fun a j l => by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    exact a j,fun a j => a _ (Nat.succ_pos j)⟩

theorem base_pos (i : Irreducible Q) (z : aeval p Q = 0) : 0 < base Q := by
  rw [base,Int.natAbs_pos,Ne,content_eq_zero_iff,divX_eq_zero_iff]
  intro a
  have h : aeval p (C (Q.coeff 0)) = 0 := (congrArg (aeval p) a).symm.trans z
  have y : Q.coeff 0 = 0 := by simpa using h
  exact i.ne_zero (a.trans (by rw [y,C_0]))

/-- If the constant term is a unit, the whole base is invertible. -/
theorem base_unit (l : IsUnit (eval 0 Q)) :
    IsCoprime Q (C (base Q : ℤ)) := by
  have h : C (base Q : ℤ) ∣ Q.divX := by
    rw [dvd_content_iff_C_dvd.symm,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact dvd_refl _
  obtain ⟨G,b⟩ := h
  obtain ⟨u,a⟩ := isUnit_iff_dvd_one.mp l
  have t := Q.X_mul_divX_add
  rw [b,coeff_zero_eq_eval_zero] at t
  refine ⟨C u,- (C u * X * G),?_⟩
  calc
    _ = C u * (X * (C (base Q : ℤ) * G) + C (eval 0 Q)) +
        -(C u * X * G) * C (base Q : ℤ) := by rw [t]
    _ = C (eval 0 Q) * C u := by ring
    _ = 1 := by rw [← map_mul, ← a, map_one]

/-- For a prime dividing an invertible integer, reduction makes
the polynomial a constant unit. Every higher coefficient disappears. -/
theorem prime_base (a : q.Prime) (b : q ∣ N) (v : IsCoprime Q (C (N : ℤ))) :
    q ∣ base Q := by
  let _ : Fact q.Prime := ⟨a⟩
  let f := Int.castRingHom (ZMod q)
  have s := v.map (Polynomial.mapRingHom f)
  change IsCoprime (Q.map f) ((C (N : ℤ)).map f) at s
  have e : f (N : ℤ) = 0 := by simpa [f] using (ZMod.natCast_eq_zero_iff _ q).mpr b
  rw [map_C,e,C_0,isCoprime_zero_right] at s
  apply base_dvd_iff.mpr
  intro j l
  have c := coeff_eq_zero_of_natDegree_lt ((natDegree_eq_zero_of_isUnit s).trans_lt l)
  rw [coeff_map] at c
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp c

theorem base_power_iff (l : IsUnit (eval 0 Q)) (b : 0 < base Q) (n : 0 < N) :
    IsCoprime Q (C (N : ℤ)) ↔ ∃ m : ℕ, N ∣ base Q ^ m := by
  constructor
  · intro h
    rw [Nat.exists_dvd_pow_iff n.ne' b.ne']
    intro q a
    obtain ⟨t,d,_⟩ := Nat.mem_primeFactors.mp a
    exact Nat.mem_primeFactors.mpr ⟨t,prime_base t d h,b.ne'⟩
  rintro ⟨m,d⟩
  apply (base_unit l).pow_right (n := m) |>.of_isCoprime_of_dvd_right
  rw [← map_pow,← Nat.cast_pow]
  exact map_dvd C (by exact_mod_cast d : (N : ℤ) ∣ ↑(base Q ^ m))

end Rati.Condensation.Law.BitPoly
