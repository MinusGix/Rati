/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchOdds
import Rati.LogicalInduction.UniversalDiscount

/-!
# Computing the greatest overnight discount from two endpoint prices

The endpoint fractions are the prices of the two affine payoffs that
take values zero and one at opposite ends of the current interval.
A quote in the next interval gives both payoffs strictly positive prices
in today's coordinates. The old price can be zero, in which case no
positive fraction of that payoff can be financed.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x : Path} {n m : ℕ} {p v : Unit → R} {r w : R} {P : Market Unit R}

/-- Each ratio uses both quotes in the coordinates of the old interval. -/
def retained (x : Path) (n : ℕ) (p v : R) : R :=
  min (frac x n p false / frac x n v false)
      (frac x n p true / frac x n v true)

theorem frac_pos_of_later (hn : n < m) (hw : w ∈ (stream R x).atDay m) (b : Bool) :
    0 < frac x n w b := by
  have bound := abs_le.mp (inside hn hw)
  have pos := radius_pos R n
  refine div_pos ?_ (by positivity : 0 < 2 * radius R n)
  split <;> linarith [bound.1, bound.2]

private theorem floor_interp (x : Path) (n : ℕ) (p : Unit → R) (q : Portfolio Unit R) (a : R) :
    frac x n (p ()) true * (value (payoff (endpoint R x n true)) q - a) +
    frac x n (p ()) false * (value (payoff (endpoint R x n false)) q - a) =
      value p q - a := by
  have grossEq := interp x n (p ()) 0 q
  have cash := congrArg (fun t => t * (1 + a)) (frac_sum x n (p ()))
  simp only [gross, sub_zero] at grossEq
  simp only [scalar_value, payoff]
  linarith only [grossEq, cash]

/-- The two endpoint payoffs test every affine floor inequality.
This reduction needs no interiority assumption on either quote. -/
theorem carries_iff_frac :
    Carries ((stream R x).atDay n) payoff p v r ↔
      0 ≤ r ∧ ∀ b, r * frac x n (v ()) b ≤ frac x n (p ()) b := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro pay b
    let q : Portfolio Unit R := Finsupp.single () (if b then 1 else -1)
    let a := q () * center R x n - radius R n
    have pos : 0 < 2 * radius R n := mul_pos zero_lt_two (radius_pos R n)
    have eq (u : Unit → R) : value u q - a = 2 * radius R n * frac x n (u ()) b := by
      rw [scalar_value, frac, mul_div_cancel₀ _ pos.ne']
      cases b <;> simp [a, q] <;> ring
    have low (z) (hz : z ∈ (stream R x).atDay n) : a ≤ value (payoff z) q := by
      rw [← sub_nonneg, eq]
      exact mul_nonneg pos.le (frac_nn hz b)
    have limit := pay q a low
    rw [eq, eq, mul_left_comm] at limit
    exact le_of_mul_le_mul_left limit pos
  intro limit q a low
  have nn (b : Bool) := sub_nonneg.mpr (low _ (endpoint_live R x n b))
  have le := add_le_add (mul_le_mul_of_nonneg_right (limit true) (nn true))
    (mul_le_mul_of_nonneg_right (limit false) (nn false))
  simpa only [mul_assoc, ← mul_add, floor_interp] using le

/-- A feasible later quote makes both denominators positive. -/
theorem carries_iff_retained (hn : n < m) (hv : v () ∈ (stream R x).atDay m) :
    Carries ((stream R x).atDay n) payoff p v r ↔
      0 ≤ r ∧ r ≤ retained x n (p ()) (v ()) := by
  rw [carries_iff_frac, retained, le_min_iff, le_div_iff₀ (frac_pos_of_later hn hv false),
    le_div_iff₀ (frac_pos_of_later hn hv true)]
  refine and_congr_right fun _ => ⟨fun h => ⟨h false, h true⟩, ?_⟩
  rintro ⟨left, right⟩ (_ | _)
  · exact left
  exact right

/-- This also applies if several updates are skipped. -/
theorem retained_best_of_mem (hp : p () ∈ (stream R x).atDay n)
    (hn : n < m) (hv : v () ∈ (stream R x).atDay m) :
    BestCarry ((stream R x).atDay n) payoff p v (retained x n (p ()) (v ())) := by
  have nn (b : Bool) := div_nonneg (frac_nn hp b) (frac_pos_of_later hn hv b).le
  refine ⟨(carries_iff_retained hn hv).mpr ⟨le_min (nn false) (nn true), le_rfl⟩, ?_⟩
  exact fun _ h => ((carries_iff_retained hn hv).mp h).2

/-- The largest feasible discount for every overnight step, including
one starting exactly at either endpoint. -/
theorem retained_best (inside : ∀ i, P i () ∈ (stream R x).atDay i) (n : ℕ) :
    BestCarry ((stream R x).atDay n) payoff (P n) (P (n+1))
      (retained x n (P n ()) (P (n+1) ())) :=
  retained_best_of_mem (inside n) (Nat.lt_succ_self n) (inside (n+1))

end Rati.LogicalInduction.Branching.Odds
