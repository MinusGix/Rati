/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchPrediction
import Rati.LogicalInduction.UniversalInterval

/-!
# A family of binary evidence streams for one bounded claim

Start at the interval [0,1]. Each new bit selects the left or right
subinterval of one quarter of the previous length, centered halfway
from the middle to the corresponding endpoint. The public interval on
day `n` determines, and is determined by, the first `n` bits.

Every path admits safe prices with uniform constants. To find such
prices *online* the learner needs information about its possible futures.
-/

namespace Rati.LogicalInduction.Branching

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {m n : ℕ}

section Model
variable (R)

def radius (n : ℕ) : R := (1/2) * (1/4 : R)^n

def center (x : Path) : ℕ → R
  | 0 => 1/2
  | i+1 => center x i + if x i then radius R i / 2 else -(radius R i / 2)

theorem radius_pos (n : ℕ) : 0 < radius R n := by unfold radius; positivity

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem radius_succ (i : ℕ) : radius R (i + 1) = radius R i / 4 := by
  unfold radius
  rw [pow_succ]
  ring

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem center_online : Online (center R) := by
  intro x y n h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [center, center, ih (h.mono (Nat.le_succ n)), h n (Nat.lt_succ_self n)]

/-- Midpoints move by half the current radius. -/
theorem offset (x : Path) (n : ℕ) :
    |center R x (n + 1) - center R x n| = radius R n / 2 := by
  have pos := radius_pos R n
  rw [center, add_sub_cancel_left]
  split <;> simp [abs_of_pos (half_pos pos)]

def tree (x : Path) : Bands R where
  center := center R x
  radius := radius R
  nn i := (radius_pos R i).le
  shrink i := by rw [offset, radius_succ]; linarith [radius_pos R i]

/-- Only one ordinary claim is traded. -/
abbrev stream (x : Path) : WorldStream R := (tree R x).worlds

theorem possible (x : Path) (n : ℕ) : center R x n ∈ (stream R x).atDay n := by
  change |center R x n - center R x n| ≤ radius R n
  simpa using (radius_pos R n).le

theorem initial (x : Path) (w : R) :
    w ∈ (stream R x).atDay 0 ↔ 0 ≤ w ∧ w ≤ 1 := by
  change |w-1/2| ≤ 1/2 * (1/4 : R)^0 ↔ _
  rw [abs_le, pow_zero]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

end Model

/-- Every later possible payoff is on the announced side and at least
a quarter of the old radius away from the dividing point. -/
theorem side {w : R} (hn : n < m) (hw : w ∈ (stream R x).atDay m) :
    if x n then center R x n + radius R n / 4 ≤ w
    else w ≤ center R x n - radius R n / 4 := by
  have h : |w - center R x (n + 1)| ≤ radius R (n + 1) := (stream R x).anti hn hw
  rw [center, radius_succ, abs_le] at h
  cases e : x n <;> simp [e] at h ⊢ <;> linarith [h.1, h.2]

/-- In fact every later possible payoff is uniformly inside today's interval. -/
theorem inside {w : R} (hn : n < m) (hw : w ∈ (stream R x).atDay m) :
    |w - center R x n| ≤ 3 * radius R n / 4 := by
  have h : |w - center R x (n + 1)| ≤ radius R (n + 1) := (stream R x).anti hn hw
  have a := abs_sub_le w (center R x (n + 1)) (center R x n)
  rw [radius_succ] at h
  rw [offset] at a
  linarith

theorem prefix_iff_interval (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    Same x y n ↔ (stream R x).atDay n = (stream R y).atDay n := by
  constructor
  · intro h
    change band (center R x n) (radius R n) = band (center R y n) (radius R n)
    rw [center_online R x y n h]
  intro eq
  have hx := possible R x n
  have hy : center R x n ∈ (stream R y).atDay n := eq ▸ hx
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have pre : Same x y i := fun j hj => ih j hj (hj.trans hi)
    have l := side hi hx
    have r := side hi hy
    rw [center_online R x y i pre] at l
    have h := radius_pos R i
    cases a : x i <;> cases b : y i <;> first | rfl | simp [a, b] at l r; linarith

/-- Prices staying in the middle three quarters have a common depth bound. -/
theorem interior_depth {p : R} (h : |p - center R x n| ≤ 3 * radius R n / 4) :
    Centered ((stream R x).atDay n) payoff (payoff p) 7 := by
  intro q risk w hw
  let v := (8*p-w)/7
  have member : v ∈ (stream R x).atDay n := by
    change |w - center R x n| ≤ radius R n at hw
    change |v - center R x n| ≤ radius R n
    rw [abs_le] at h hw ⊢
    unfold v
    constructor <;> linarith [h.1, h.2, hw.1, hw.2]
  have hv := risk v member
  simp only [profit_value, scalar_value, payoff, v] at hv ⊢
  linarith

end Rati.LogicalInduction.Branching
