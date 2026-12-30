/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.QuoteDistance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Checking a proposed portfolio and a mixture with exact arithmetic

The candidate might come from a numerical approximation. Only the
proposed positions and row weights enter these checks. In particular
the proofs require no estimate of the numerical trajectory's error.
-/

public section

namespace Rati.LogicalInduction.QuoteDistance

open Finset

/-- Bounds on the distance, and a profit floor after allowing for an
uncertain payoff. The reported portfolio is not assumed normalized. -/
structure Receipt (I J : Type) where
  w : I → ℚ
  h : J → ℚ
  lower : ℚ
  upper : ℚ
  floor : ℚ

namespace Receipt

variable {I J : Type} [Fintype I] [Fintype J] (r : Receipt I J)

/-- Use zero exposure if only the trivial lower bound is claimed. -/
@[expose] def unit (j : J) : ℚ :=
  if r.lower = 0 then 0 else r.h j / ∑ k, |r.h k|

variable (A : I → J → ℚ) (v : J → ℚ) (τ : ℚ)

@[expose] def check [DecidableEq I] [DecidableEq J] : Bool :=
  decide ((∀ i, 0 ≤ r.w i) ∧ (∑ i, r.w i = 1) ∧
    (∀ j, |v j - ∑ i, r.w i * A i j| ≤ r.upper) ∧
    (∑ j, |r.unit j| ≤ 1) ∧
    (∀ i, r.lower ≤ ∑ j, r.unit j * (v j - A i j)) ∧
    (∀ i, r.floor + τ * (∑ j, |r.h j|) ≤ ∑ j, r.h j * (v j - A i j)))

variable [Nonempty I] [Nonempty J] [DecidableEq I] [DecidableEq J]

/-- The guarantees apply to the submitted rational values. -/
theorem sound (ok : r.check A v τ = true) :
    (r.lower ≤ (optimal A v).δ ∧ (optimal A v).δ ≤ r.upper) ∧
    ∀ y, (optimal A y).δ ≤ τ → r.floor ≤ ∑ j, r.h j * (v j - y j) := by
  unfold check at ok
  obtain ⟨hw,one,err,norm,low,profit⟩ := of_decide_eq_true ok
  refine ⟨⟨((optimal A v).guarantees_iff _).mpr ⟨r.unit,norm,low⟩,
    ((optimal A v).fits_iff _).mpr ⟨r.w,hw,one,err⟩⟩, fun y cover => ?_⟩
  obtain ⟨w,hp,total,near⟩ := ((optimal A y).fits_iff _).mp cover
  have earn : r.floor + τ * (∑ j, |r.h j|) ≤
      ∑ j, r.h j * (v j - ∑ i, w i * A i j) := by
    refine le_trans (b := ∑ i, w i * ∑ j, r.h j * (v j - A i j)) ?_ ?_
    · simpa only [← sum_mul, total, one_mul] using
        (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (profit i) (hp i))
    · apply le_of_eq
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_left_comm (w _) (r.h j), ← mul_sum, mul_sub, sum_sub_distrib,
        ← sum_mul, total, one_mul]
  have upper : (∑ j, r.h j * (y j - ∑ i, w i * A i j)) ≤ τ * ∑ j, |r.h j| := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [mul_comm τ]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (near j) (abs_nonneg _)
  simp only [mul_sub, sum_sub_distrib] at upper earn ⊢
  linarith only [upper, earn]

end Receipt

end Rati.LogicalInduction.QuoteDistance
