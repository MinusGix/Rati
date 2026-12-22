/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Basic

/-!
# Bets settled by physics

There are worlds with probabilities, places in them, and a rule for paying tickets. Nothing is
called an observer.
-/

@[expose] public section

namespace Rati.Patterns
open Finset

variable {W S : Type*} [Fintype W] [Fintype S]

/-- `paid w s` is how many tickets world `w` honors at place `s`. It is zero where the pattern
in question does not occur. This is the probability of `w` times the tickets honored in it. -/
def weight (prob : W → ℚ) (paid : W → S → ℚ) (w : W) : ℚ := prob w * ∑ s, paid w s

/-- Expected gain when a ticket for `A` is bought at `price` at every place that pays. -/
def gain (prob : W → ℚ) (paid : W → S → ℚ) (A : W → Prop) [DecidablePred A] (price : ℚ) : ℚ :=
  ∑ w, prob w * ∑ s, paid w s * ((if A w then 1 else 0) - price)

/-- The share of `q` that lies in `A`. -/
def share (q : W → ℚ) (A : W → Prop) [DecidablePred A] : ℚ :=
  (∑ w, if A w then q w else 0) / ∑ w, q w

/-- How a world is divided into places matters only through how many tickets it honors. -/
theorem gain_eq (prob : W → ℚ) (paid : W → S → ℚ) (A : W → Prop) [DecidablePred A] (p : ℚ) :
    gain prob paid A p =
      (∑ w, if A w then weight prob paid w else 0) - p * ∑ w, weight prob paid w := by
  rw [gain, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [← sum_mul, weight]
  split_ifs <;> ring

/-- Buying is worthwhile exactly below the share of honored tickets that win. -/
theorem worthwhile_iff (prob : W → ℚ) (paid : W → S → ℚ) (A : W → Prop) [DecidablePred A]
    (p : ℚ) (pos : 0 < ∑ w, weight prob paid w) :
    0 < gain prob paid A p ↔ p < share (weight prob paid) A := by
  rw [gain_eq, share, lt_div_iff₀ pos, sub_pos]

/-- Fair prices for all questions carry exactly this information: one weight for each world,
up to a common factor. -/
theorem same_prices_iff (q r : W → ℚ) (hq : 0 < ∑ w, q w) (hr : 0 < ∑ w, r w) :
    (∀ (A : W → Prop) [DecidablePred A], share q A = share r A) ↔
      ∃ k > 0, ∀ w, r w = k * q w := by
  classical
  constructor
  · intro h
    refine ⟨(∑ w, r w) / ∑ w, q w, div_pos hr hq, fun w => ?_⟩
    have := h (fun v => v = w)
    simp only [share, sum_ite_eq', mem_univ, ite_true] at this
    rw [div_eq_div_iff hq.ne' hr.ne'] at this
    field_simp
    linarith
  · rintro ⟨k, hk, h⟩ A _
    have e : (∑ w, if A w then r w else 0) = k * ∑ w, if A w then q w else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun w _ => by split_ifs <;> simp [h w]
    simp only [share]
    rw [e, sum_congr rfl fun w _ => h w, ← mul_sum, mul_div_mul_left _ _ hk.ne']

/-! ## A fair coin: one waking after heads (`true`), two after tails -/

def coin : Bool → ℚ := fun _ => 1/2
/-- Each waking's ticket is honored. -/
def each : Bool → Fin 2 → ℚ := fun heads s => if heads ∧ s = 1 then 0 else 1
/-- One ticket is honored in each world. -/
def once : Bool → Fin 2 → ℚ := fun _ s => if s = 0 then 1 else 0
/-- One waking is drawn at random and its ticket is honored. -/
def drawn : Bool → Fin 2 → ℚ := fun heads s => if heads then (if s = 0 then 1 else 0) else 1/2

theorem heads_each : share (weight coin each) (· = true) = 1/3 := by
  norm_num [share, weight, coin, each, Fin.sum_univ_two]
theorem heads_once : share (weight coin once) (· = true) = 1/2 := by
  norm_num [share, weight, coin, once, Fin.sum_univ_two]
theorem heads_drawn : share (weight coin drawn) (· = true) = 1/2 := by
  norm_num [share, weight, coin, drawn, Fin.sum_univ_two]

end Rati.Patterns
