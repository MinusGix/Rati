/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitRadical
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Which reciprocal prime radicals pass the copying test?
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {d q M a : ℕ}

/-- If a constant has an inverse modulo a reciprocal radical,
every one of its prime factors must divide the base. -/
theorem constant_prime (l : 0 < d) (p : q.Prime) (h : q ∣ a)
    (v : IsCoprime (radical M d) (C (a : ℤ))) : q ∣ M := by
  let _ : Fact q.Prime := ⟨p⟩
  let f := Int.castRingHom (ZMod q)
  have s := v.map (Polynomial.mapRingHom f)
  change IsCoprime ((radical M d).map f) ((C (a : ℤ)).map f) at s
  have e : f (a : ℤ) = 0 := by simpa [f] using (ZMod.natCast_eq_zero_iff _ q).mpr h
  rw [map_C,e,C_0,isCoprime_zero_right] at s
  have c := coeff_eq_zero_of_natDegree_lt (n := d)
    ((natDegree_eq_zero_of_isUnit s).trans_lt l)
  rw [radical,Polynomial.map_sub,Polynomial.map_one,Polynomial.map_mul,map_C,
    Polynomial.map_pow,map_X,coeff_sub,coeff_one,coeff_C_mul_X_pow] at c
  have z : (M : ZMod q) = 0 := by simpa [l.ne',f] using c
  exact (ZMod.natCast_eq_zero_iff M q).mp z

theorem constant_coprime (p : M.Prime) (l : 0 < d) (a0 : 0 < a) :
    IsCoprime (radical M d) (C (a : ℤ)) ↔ ∃ k : ℕ, a = M ^ k := by
  constructor
  · intro v
    refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd a0.ne' (fun {q} b y => ?_)⟩
    exact ((Nat.dvd_prime p).mp (constant_prime l b y v)).resolve_left b.ne_one
  rintro ⟨k,rfl⟩
  rw [Nat.cast_pow,map_pow]
  have h : IsCoprime (radical M d) (C (M : ℤ)) :=
    ⟨1,X ^ d,by unfold radical; ring⟩
  exact h.pow_right

theorem radical_slope (p : M.Prime) (l : 0 < d) :
    IsCoprime (radical M d) (derivative (radical M d)) ↔ ∃ k : ℕ, d = M ^ k := by
  have z : derivative (radical M d) =
      - (C (M : ℤ) * (C (d : ℤ) * X ^ (d - 1))) := by
    simp only [radical,map_sub,derivative_one,derivative_C_mul,derivative_X_pow,zero_sub]
  rw [z,IsCoprime.neg_right_iff,← constant_coprime p l l]
  constructor
  · exact fun h => h.of_mul_right_right.of_mul_right_left
  intro h
  have w : IsCoprime (radical M d) (C (M : ℤ) * X ^ d) :=
    ⟨1,1,by unfold radical; ring⟩
  exact w.of_mul_right_left.mul_right (h.mul_right
    (w.of_mul_right_right.of_isCoprime_of_dvd_right (pow_dvd_pow X (Nat.sub_le _ _))))

/-- For prime M both tests have a closed form. -/
theorem radical_passes (p : M.Prime) (l : 0 < d) :
    Passes (radical M d) ↔ M = 2 ∧ ∃ k : ℕ, d = 2 ^ k := by
  constructor
  · intro a
    have h := Int.isUnit_eq_one_or a.right
    simp only [radical, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, one_pow,
      mul_one] at h
    have m := p.two_le
    have e : M = 2 := by omega
    rw [← e]
    exact ⟨rfl,(radical_slope p l).mp a.slope⟩
  rintro ⟨rfl,z⟩
  exact ⟨by simp [radical, l.ne'],by norm_num [radical],(radical_slope p l).mpr z⟩

end Rati.Condensation.Law.BitPoly
