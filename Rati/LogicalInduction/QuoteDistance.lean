/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Math.RationalMinimax
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Distance of quotes from a finite list of worlds

A mixture of worlds gives an upper bound on the uniform distance to the
rational convex hull. A portfolio of unit or smaller ℓ¹ norm gives a lower
bound via its sure gain when sold. Finite rational minimax gives a pair of
matching certificates, including when the distance is zero.

A critic built at an earlier estimate of the quotes still bounds distance
at publication, with an additive error twice the uniform forecast error.
The world list is fixed in this comparison.
-/

public section

namespace Rati.LogicalInduction.QuoteDistance

open Finset

variable {I Φ : Type} [Fintype I] [Fintype Φ]

/-- Primal and dual certificates at the same rational radius. Positive
coefficients of the portfolio are sold, negative ones bought. -/
structure Witness (eval : I → Φ → ℚ) (v : Φ → ℚ) where
  δ : ℚ
  nonneg : 0 ≤ δ
  w : I → ℚ
  w_nonneg : ∀ i, 0 ≤ w i
  w_sum : ∑ i, w i = 1
  error : ∀ φ, |v φ - ∑ i, w i * eval i φ| ≤ δ
  h : Φ → ℚ
  norm : ∑ φ, |h φ| ≤ 1
  profit : ∀ i, δ ≤ ∑ φ, h φ * (v φ - eval i φ)

variable [Nonempty Φ]

/-- Uniform coordinate error controls the error of any unit portfolio. -/
theorem exposure_le {v P h : Φ → ℚ} {ε : ℚ} (norm : ∑ φ, |h φ| ≤ 1)
    (err : ∀ φ, |v φ - P φ| ≤ ε) :
    |∑ φ, h φ * (v φ - P φ)| ≤ ε := by
  have he := (abs_nonneg _).trans (err (Classical.arbitrary Φ))
  calc
    _ ≤ ∑ φ, |h φ * (v φ - P φ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ φ, |h φ| * ε := sum_le_sum fun φ _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (err φ) (abs_nonneg _)
    _ ≤ ε := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left he norm

/-- No sure profit of an admissible portfolio can exceed the uniform
error of any probability mixture of the worlds. -/
theorem weak_duality (eval : I → Φ → ℚ) (v : Φ → ℚ)
    {w : I → ℚ} {h : Φ → ℚ} {ε z : ℚ}
    (hw : ∀ i, 0 ≤ w i) (one : ∑ i, w i = 1)
    (err : ∀ φ, |v φ - ∑ i, w i * eval i φ| ≤ ε)
    (norm : ∑ φ, |h φ| ≤ 1)
    (profit : ∀ i, z ≤ ∑ φ, h φ * (v φ - eval i φ)) : z ≤ ε := by
  calc
    z = ∑ i, w i * z := by rw [← sum_mul, one, one_mul]
    _ ≤ ∑ i, w i * ∑ φ, h φ * (v φ - eval i φ) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (profit i) (hw i)
    _ = ∑ φ, h φ * (v φ - ∑ i, w i * eval i φ) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun φ _ => ?_
      simp only [mul_left_comm (w _) (h φ), ← mul_sum, mul_sub, sum_sub_distrib,
        ← sum_mul, one, one_mul]
    _ ≤ ε := (le_abs_self _).trans (exposure_le norm err)

/-- The maximizing player's pure actions sell a signed coordinate,
and the minimizing player's actions select a listed world. -/
theorem exists_witness [Nonempty I] (eval : I → Φ → ℚ) (v : Φ → ℚ) :
    Nonempty (Witness eval v) := by
  let u (a : Φ × Bool) (i : I) :=
    if a.2 then v a.1 - eval i a.1 else -(v a.1 - eval i a.1)
  obtain ⟨p, w, δ, ⟨hp, one⟩, ⟨hw, total⟩, gain, risk⟩ := Rati.Math.rational_minimax u
  have error (φ) : |v φ - ∑ i, w i * eval i φ| ≤ δ := by
    have hi := risk (φ, true)
    have lo := risk (φ, false)
    simp only [u, Bool.false_eq_true, ite_true, ite_false, mul_neg, sum_neg_distrib,
      mul_sub, sum_sub_distrib, ← sum_mul, total, one_mul] at hi lo
    exact abs_le.mpr ⟨neg_le.mp lo, hi⟩
  refine ⟨⟨δ, (abs_nonneg _).trans (error (Classical.arbitrary Φ)), w, hw, total,
    error, (fun φ => p (φ, true) - p (φ, false)), ?_, ?_⟩⟩
  · calc
      _ ≤ ∑ φ, (p (φ, true) + p (φ, false)) := sum_le_sum fun φ _ => by
        rw [abs_le]
        constructor <;> linarith only [hp (φ, true), hp (φ, false)]
      _ = 1 := by simpa only [Fintype.sum_prod_type, Fintype.sum_bool] using one
  · intro i
    apply (gain i).trans_eq
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, u, Bool.false_eq_true,
      ite_true, ite_false, mul_neg, sub_mul]
    simp only [sub_eq_add_neg]

/-- A fixed choice of matching certificates. The optimal value is unique,
but the attaining mixtures and portfolios need not be. -/
noncomputable def optimal [Nonempty I] (eval : I → Φ → ℚ) (v : Φ → ℚ) :
    Witness eval v := Classical.choice (exists_witness eval v)

namespace Witness

variable {eval : I → Φ → ℚ} {v P : Φ → ℚ} (C : Witness eval v)

/-- Exact membership in the closed uniform neighborhood of the rational
convex hull, including the boundary. -/
theorem fits_iff (ε : ℚ) :
    C.δ ≤ ε ↔ ∃ w : I → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      ∀ φ, |v φ - ∑ i, w i * eval i φ| ≤ ε := by
  constructor
  · exact fun le => ⟨C.w, C.w_nonneg, C.w_sum, fun φ => (C.error φ).trans le⟩
  · rintro ⟨w, hw, total, err⟩
    exact weak_duality eval v hw total err C.norm C.profit

/-- The largest sure profit at unit gross exposure is the distance. -/
theorem guarantees_iff (z : ℚ) :
    z ≤ C.δ ↔ ∃ h : Φ → ℚ, (∑ φ, |h φ| ≤ 1) ∧
      ∀ i, z ≤ ∑ φ, h φ * (v φ - eval i φ) := by
  constructor
  · exact fun le => ⟨C.h, C.norm, fun i => le.trans (C.profit i)⟩
  · rintro ⟨h, norm, profit⟩
    exact weak_duality eval v C.w_nonneg C.w_sum C.error norm profit

/-- Upper bound on the portfolio's payoff in every listed world. -/
@[expose] def upper := (∑ φ, C.h φ * v φ) - C.δ

omit [Nonempty Φ] in
theorem valid (i : I) : ∑ φ, C.h φ * eval i φ ≤ C.upper := by
  have h := C.profit i
  simp only [mul_sub, sum_sub_distrib] at h
  exact le_sub_comm.mp h

omit [Nonempty Φ] in
theorem tight : (∑ φ, C.h φ * v φ) - C.upper = C.δ :=
  sub_sub_cancel _ _

/-- A portfolio built from an earlier estimate still detects its original
gap up to the error in predicting the published quotes. -/
theorem bound (P : Φ → ℚ) {ε : ℚ} (err : ∀ φ, |v φ - P φ| ≤ ε) :
    C.δ ≤ max 0 ((∑ φ, C.h φ * P φ) - C.upper) + ε := by
  have h := (abs_le.mp (exposure_le C.norm err)).2
  simp only [mul_sub, sum_sub_distrib] at h
  linarith only [h, C.tight, le_max_right 0 ((∑ φ, C.h φ * P φ) - C.upper)]

theorem transfer (D : Witness eval P) {ε : ℚ} (err : ∀ φ, |v φ - P φ| ≤ ε) :
    D.δ ≤ C.δ + ε := by
  refine (D.fits_iff _).mpr ⟨C.w, C.w_nonneg, C.w_sum, fun φ => ?_⟩
  rw [abs_sub_comm]
  refine (abs_sub_le _ (v φ) _).trans (add_le_add ?_ (err φ))
  rw [abs_sub_comm]
  exact C.error φ

/-- For a fixed list of worlds, distance is 1-Lipschitz in the quote. -/
theorem lipschitz (D : Witness eval P) {ε : ℚ} (err : ∀ φ, |v φ - P φ| ≤ ε) :
    |C.δ - D.δ| ≤ ε := by
  have rev := D.transfer C (fun φ => (abs_sub_comm _ _).trans_le (err φ))
  rw [abs_le]
  constructor <;> linarith only [C.transfer D err, rev]

/-- Bound the distance of the published quotes using only the old
portfolio's positive violation and a uniform forecast error. -/
theorem published_bound (D : Witness eval P) {ε : ℚ} (err : ∀ φ, |v φ - P φ| ≤ ε) :
    D.δ ≤ max 0 ((∑ φ, C.h φ * P φ) - C.upper) + 2 * ε := by
  linarith only [C.transfer D err, C.bound P err]

end Witness

end Rati.LogicalInduction.QuoteDistance
