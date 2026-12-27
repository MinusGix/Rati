/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitTest
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rational powers and the two endpoint constraints
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open IntermediateField
variable {p : ℝ} {d : ℕ} {Q : ℤ[X]}

/-- If some positive power is rational, the power given by
the field degree is rational. Use the norm in the simple extension. -/
theorem degree_power (a : IsIntegral ℚ p) (u : 0 ≤ p) (l : 0 < d)
    {q : ℚ} (e : p ^ d = q) :
    ∃ b : ℚ, p ^ (minpoly ℚ p).natDegree = b := by
  let x := AdjoinSimple.gen ℚ p
  have h : x ^ d = algebraMap ℚ ℚ⟮p⟯ q := by
    apply Subtype.ext
    change p ^ d = algebraMap ℚ ℝ q
    exact e
  have v := congrArg (Algebra.norm ℚ) h
  rw [map_pow, Algebra.norm_algebraMap, adjoin.finrank a] at v
  refine ⟨|Algebra.norm ℚ x|, ?_⟩
  rw [Rat.cast_abs]
  apply (pow_left_inj₀ (pow_nonneg u _) (abs_nonneg _) l.ne').mp
  have t := congrArg (algebraMap ℚ ℝ) v
  rw [map_pow,map_pow,show algebraMap ℚ ℝ q = p ^ d from e.symm] at t
  change (Algebra.norm ℚ x : ℝ) ^ d = _ at t
  rw [← abs_pow, t, ← pow_mul, ← pow_mul, mul_comm d, abs_of_nonneg (pow_nonneg u _)]

private theorem unit_sq {x : ℤ} (l : IsUnit x) :
    ((algebraMap ℤ ℚ) x) ^ 2 = 1 := by
  rcases Int.isUnit_eq_one_or l with e | e <;> simp [e]

/-- For a bias with a rational power the integer endpoint
conditions force the field-degree power to be exactly one half. -/
theorem power_half (i : Irreducible Q) (z : aeval p Q = 0)
    (s : IsUnit (eval 0 Q)) (t : IsUnit (eval 1 Q))
    (u : 0 ≤ p) (l : 0 < d) {q : ℚ} (e : p ^ d = q) :
    p ^ (minpoly ℚ p).natDegree = 1 / 2 := by
  let T := Q.map (algebraMap ℤ ℚ)
  have b : Irreducible T :=
    ((primitive i z).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp i
  have a : aeval p T = 0 := (aeval_map_algebraMap ℚ _ _).trans z
  have r := (show IsAlgebraic ℚ p from ⟨T,b.ne_zero,a⟩).isIntegral
  obtain ⟨c,f⟩ := degree_power r u l e
  have m := minpoly.natDegree_pos r
  have y : X ^ (minpoly ℚ p).natDegree - C c = minpoly ℚ p := by
    refine minpoly.unique ℚ p (monic_X_pow_sub_C c m.ne') ?_ ?_
    · rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]
      exact f
    intro R w k
    rw [degree_X_pow_sub_C m, ← degree_eq_natDegree (minpoly.ne_zero r)]
    exact minpoly.degree_le_of_ne_zero _ _ w.ne_zero k
  have g := (minpoly.eq_of_irreducible b a).trans y.symm
  have v (x : ℤ) (w : IsUnit (eval x Q)) :
      (eval (algebraMap ℤ ℚ x) (X ^ (minpoly ℚ p).natDegree - C c)) ^ 2 =
        T.leadingCoeff⁻¹ ^ 2 := by
    rw [← g,eval_mul,eval_C,mul_pow]
    unfold T
    rw [eval_map_apply,unit_sq w,one_mul]
  have j := (v 0 s).trans (v 1 t).symm
  simp only [map_zero,map_one,eval_sub,eval_pow,eval_X,eval_C,zero_pow m.ne',one_pow] at j
  have k : c = 1 / 2 := by nlinarith only [j]
  rw [f,k]
  norm_num

/-- Once the field-degree power is rational it generates
every rational power with nonnegative integral exponent. -/
theorem degree_dvd (u : 0 < p) {a b : ℚ}
    (h : p ^ (minpoly ℚ p).natDegree = a) (w : p ^ d = b) :
    (minpoly ℚ p).natDegree ∣ d := by
  let k := (minpoly ℚ p).natDegree
  have v : p ^ k = a := h
  by_cases e : k = 0
  · by_cases l : d = 0
    · exact (l.symm ▸ dvd_zero _)
    exfalso
    have i : IsAlgebraic ℚ p := by
      exact ⟨X ^ d - C b,(monic_X_pow_sub_C b l).ne_zero, by
        rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]; exact w⟩
    exact (minpoly.natDegree_pos i.isIntegral).ne' e
  apply Nat.dvd_of_mod_eq_zero
  by_contra t
  have b' : p ^ (d % k) = algebraMap ℚ ℝ (b / a ^ (d / k)) := by
    rw [map_div₀,map_pow,show algebraMap ℚ ℝ b = p ^ d from w.symm,
      show algebraMap ℚ ℝ a = p ^ k from v.symm]
    apply (eq_div_iff (by positivity)).mpr
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  have r : aeval p (X ^ (d % k) - C (b / a ^ (d / k))) = 0 := by
    rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]
    exact b'
  have z := natDegree_le_of_dvd (minpoly.dvd ℚ p r) (monic_X_pow_sub_C _ t).ne_zero
  rw [natDegree_X_pow_sub_C] at z
  exact (Nat.mod_lt d (Nat.pos_of_ne_zero e)).not_ge z

end Rati.Condensation.Law.BitPoly
