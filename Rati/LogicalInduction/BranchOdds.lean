/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Branching

/-!
# Endpoint odds in the branching market

A unit-risk position has nonnegative gross payout at both endpoints.
Its payout at any other quote is the affine interpolation of these two
numbers. Two linear inequalities therefore control the return on *all*
positions, and each inequality can be tested by buying just one endpoint.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {n : ℕ} {p v B C G : R} {b : Bool} {q : Portfolio Unit R}
  {P : Market Unit R} {S : Set Path} {M : Rule (Unit → R)} {A : Rule (Bool → R)}

/-- The gross value of a position backed by one cash unit. -/
def gross (p : R) (q : Portfolio Unit R) (v : R) : R := 1 + q () * (v-p)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem gross_eq (P : Market Unit R) (i : ℕ) (q : Portfolio Unit R) (w : R) :
    1 + portfolioProfit P payoff q w i = gross (P i ()) q w := by
  simp only [profit_value, scalar_value, payoff, gross, mul_sub]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem tick_eq (P : Market Unit R) (i : ℕ) (q : Portfolio Unit R) :
    1 + tick P i q = gross (P i ()) q (P (i+1) ()) := by
  simp only [tick, scalar_value, gross, mul_sub]

def endpoint (R : Type*) [Field R] (x : Path) (n : ℕ) (b : Bool) : R :=
  if b then center R x n + radius R n else center R x n - radius R n

theorem endpoint_live (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Path) (n : ℕ) (b : Bool) : endpoint R x n b ∈ (stream R x).atDay n := by
  cases b
  · exact left _ (radius_pos R _).le
  · exact right _ (radius_pos R _).le

/-- Fraction of `v` on the side `b` when interpolating the endpoints.
For the right endpoint this is the distance from the left, divided by
the interval width. -/
def frac (x : Path) (n : ℕ) (v : R) (b : Bool) : R :=
  (if b then radius R n + (v - center R x n) else radius R n - (v - center R x n)) /
    (2 * radius R n)

theorem frac_sum (x : Path) (n : ℕ) (v : R) : frac x n v true + frac x n v false = 1 := by
  have pos := radius_pos R n
  simp only [frac, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

theorem frac_nn (h : v ∈ (stream R x).atDay n) (b : Bool) : 0 ≤ frac x n v b := by
  have hw : |v - center R x n| ≤ radius R n := h
  have pos := radius_pos R n
  apply div_nonneg _ (by positivity : 0 ≤ 2 * radius R n)
  split <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2]

theorem frac_full (x : Path) (n : ℕ) (b : Bool) :
    frac x n (endpoint R x n b) b = (1 : R) := by
  have pos := radius_pos R n
  cases b <;> simp only [endpoint, frac, ↓reduceIte, Bool.false_eq_true] <;>
    field_simp <;> ring

theorem interp (x : Path) (n : ℕ) (v p : R) (q : Portfolio Unit R) :
    frac x n v true * gross p q (endpoint R x n true) +
    frac x n v false * gross p q (endpoint R x n false) = gross p q v := by
  have pos := radius_pos R n
  simp only [frac, gross, endpoint, ↓reduceIte, Bool.false_eq_true]
  field_simp
  ring

/-- The two inequalities give a bound on every admissible gross return. -/
theorem gross_bound (h : UnitRisk (stream R x) payoff P n q)
    (limit : ∀ b, C * frac x n v b ≤ B * frac x n (P n ()) b) :
    C * gross (P n ()) q v ≤ B := by
  have nn (b : Bool) : 0 ≤ gross (P n ()) q (endpoint R x n b) := by
    rw [← gross_eq]
    exact neg_le_iff_add_nonneg'.mp (h _ (endpoint_live R x n b))
  have le := add_le_add (mul_le_mul_of_nonneg_right (limit true) (nn true))
    (mul_le_mul_of_nonneg_right (limit false) (nn false))
  simp only [mul_assoc, ← mul_add, interp] at le
  simpa [gross] using le

/-- The position paying a multiple of the fraction on the chosen side. -/
noncomputable def bet (x : Path) (n : ℕ) (p : R) (b : Bool) : Portfolio Unit R :=
  Finsupp.single () ((if b then 1 else -1) / (2 * radius R n * frac x n p b))

theorem bet_eq (pos : 0 < frac x n p b) (v : R) :
    frac x n p b * gross p (bet x n p b) v = frac x n v b := by
  have hr := radius_pos R n
  rw [gross, bet, Finsupp.single_eq_same, mul_add, mul_one, ← mul_assoc]
  field_simp
  cases b <;> simp only [frac, ↓reduceIte, Bool.false_eq_true] <;> field_simp <;> ring

theorem bet_unit (pos : 0 < frac x n (P n ()) b) :
    UnitRisk (stream R x) payoff P n (bet x n (P n ()) b) := by
  intro w hw
  rw [neg_le_iff_add_nonneg', gross_eq]
  exact nonneg_of_mul_nonneg_right ((bet_eq pos w).symm ▸ frac_nn hw b) pos

/-- Finite wealth forces a strictly positive price for both endpoints. -/
theorem frac_pos (bound : WealthAt (stream R x) payoff P 0 (B - 1)) (one : 1 ≤ B)
    (n : ℕ) (b : Bool) : 0 < frac x n (P n ()) b := by
  let r : Portfolio Unit R := Finsupp.single () (if b then 1 else -1)
  let floor := (if b then center R x n else -center R x n) - radius R n
  have low (w) (hw : w ∈ (stream R x).atDay n) : floor ≤ value (payoff w) r := by
    have h : |w - center R x n| ≤ radius R n := hw
    cases b <;> simp [floor, r, value_single, payoff] <;>
      linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  have deep := one_day_of_wealth bound (Nat.zero_le n)
  have h := centered_floor_iff.mp deep r floor low _ (endpoint_live R x n b)
  have hr := radius_pos R n
  refine div_pos ?_ (by positivity : 0 < 2 * radius R n)
  cases b <;> simp [r, floor, endpoint, payoff, value_single] at h ⊢ <;>
    nlinarith

end Rati.LogicalInduction.Branching.Odds
