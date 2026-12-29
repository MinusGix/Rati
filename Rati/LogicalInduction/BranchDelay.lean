/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchDisplay

/-!
# Exact precision needed to guarantee a profit within a deadline

A response gets to choose the next `L` bits after seeing a display.
A single order must profit uniformly across the surviving interval and
every transaction price consistent with the display. Following the same
direction for `L` steps is optimal. The threshold includes the width of
the remaining interval, even at the deadline.
-/

namespace Rati.LogicalInduction.Branching.Display

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S T : ℕ → R} {D : Rule R} {F : (ℕ → R) → Path} {P : Market Unit R}
  {x y : Path} {L i j n : ℕ} {δ w : R}
  {b : Bool} {s : R}

/-- Maximum guaranteed displacement toward either side in units of
the starting radius. -/
def margin (R : Type*) [Field R] (L : ℕ) : R :=
  2/3 - (5/3)*(1/4 : R)^L

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem margin_mul (R : Type*) [Field R] [CharZero R] (i L : ℕ) :
    margin R L * radius R i = 2 * (radius R i - radius R (i + L)) / 3 - radius R (i + L) := by
  unfold margin radius
  rw [pow_add]
  ring

theorem drift (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (same : ∀ j < L, x (i + j) = b) :
    center R x (i + L) = center R x i +
      (if b then 1 else -1) * (2 * (radius R i - radius R (i + L)) / 3) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [← Nat.add_assoc, center, same L (Nat.lt_succ_self _), radius_succ,
      ih (fun j hj => same j (Nat.lt_succ_of_lt hj))]
    split <;> ring

/-- A buyer needs an upper bound on the transaction price. A seller
needs a lower bound. Favorable errors can be arbitrarily large. -/
def SideBound (P : Market Unit R) (x : Path) (i : ℕ) (b : Bool) (δ : R) : Prop :=
  if b then P i () ≤ center R x i + δ * radius R i
  else center R x i - δ * radius R i ≤ P i ()

theorem sideBound_of_close (small : |P i () - s| ≤ δ * radius R i)
    (side : b = decide (s < center R x i)) : SideBound P x i b δ := by
  cases b
  · simp at side
    simp only [SideBound, Bool.false_eq_true, ↓reduceIte]
    linarith [(abs_le.mp small).1]
  · simp at side
    simp only [SideBound, ↓reduceIte]
    linarith [(abs_le.mp small).2]

theorem SideBound.gain (bound : SideBound P x i b δ) (same : ∀ j < L, x (i + j) = b)
    (live : w ∈ (stream R x).atDay (i + L)) :
    margin R L - δ ≤ portfolioProfit P payoff (stake R b i) w i := by
  have h : |w - center R x (i + L)| ≤ radius R (i + L) := live
  rw [drift R same] at h
  have pos := radius_pos R i
  rw [profit_value, stake, value_single, value_single, ← mul_sub, payoff]
  cases b
  · simp [SideBound] at bound
    simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, inv_mul_eq_div] at h ⊢
    rw [← neg_div, le_div_iff₀ pos, sub_mul, margin_mul]
    linarith [(abs_le.mp h).2]
  · simp [SideBound] at bound
    simp only [↓reduceIte, inv_mul_eq_div, one_mul] at h ⊢
    rw [le_div_iff₀ pos, sub_mul, margin_mul]
    linarith [(abs_le.mp h).1]

theorem SideBound.claim (bound : SideBound P x i b δ) (live : w ∈ (stream R x).atDay i) :
    -(1 + δ) ≤ portfolioProfit P payoff (stake R b i) w i := by
  have risk := bound.gain (L := 0) (fun _ h => (Nat.not_lt_zero _ h).elim) live
  rw [margin, pow_zero] at risk
  linarith

/-- Profit and risk of the direction opposite the displayed half. -/
theorem claim (small : |P i () - s| ≤ δ * radius R i)
    (side : b = decide (s < center R x i)) (live : w ∈ (stream R x).atDay i) :
    -(1 + δ) ≤ portfolioProfit P payoff (stake R b i) w i :=
  (sideBound_of_close small side).claim live

theorem gain (small : |P i () - s| ≤ δ * radius R i)
    (side : b = decide (s < center R x i)) (same : ∀ j < L, x (i + j) = b)
    (live : w ∈ (stream R x).atDay (i + L)) :
    margin R L - δ ≤ portfolioProfit P payoff (stake R b i) w i :=
  (sideBound_of_close small side).gain same live

/-- After any initial display, choose a path and an order that earns
strictly positive profit by the deadline on every compatible price. -/
def Locks (L : ℕ) (δ : R) : Prop :=
  ∀ s, ∃ (x : Path) (q : Portfolio Unit R), ∀ (P : Market Unit R),
    |P 0 () - s| ≤ δ * radius R 0 → ∀ w ∈ (stream R x).atDay L,
      0 < portfolioProfit P payoff q w 0

theorem locks_iff (nn : 0 ≤ δ) : Locks L δ ↔ δ < margin R L := by
  constructor
  · intro locks
    by_contra! low
    obtain ⟨y, q, win⟩ := locks (1/2)
    have pos := radius_pos R 0
    have bad := mul_le_mul_of_nonneg_right low pos.le
    rw [margin_mul, Nat.zero_add] at bad
    have change := abs_le.mp (centers R y (Nat.zero_le L))
    have eq : center R y 0 = 1/2 := rfl
    have nn' := mul_nonneg nn pos.le
    rcases le_total 0 (q ()) with nonneg | nonpos
    · let P : Market Unit R := fun _ _ => 1/2 + δ * radius R 0
      have h := win P (by simp [P, abs_of_nonneg nn']) _ (left (center R y L) (radius_pos R L).le)
      rw [profit_value, scalar_value, scalar_value, ← mul_sub] at h
      apply h.not_ge
      exact mul_nonpos_of_nonneg_of_nonpos nonneg (by
        dsimp only [payoff, P, tree]
        linarith [change.2])
    let P : Market Unit R := fun _ _ => 1/2 - δ * radius R 0
    have h := win P (by simp [P, abs_of_nonneg nn']) _ (right (center R y L) (radius_pos R L).le)
    rw [profit_value, scalar_value, scalar_value, ← mul_sub] at h
    apply h.not_ge
    exact mul_nonpos_of_nonpos_of_nonneg nonpos (by
      dsimp only [payoff, P, tree]
      linarith [change.1])
  intro small s
  let b := decide (s < 1/2)
  let y : Path := fun _ => b
  exact ⟨y, stake R b 0, fun P close w hw => (sub_pos.mpr small).trans_le
    (gain (x := y) close rfl (fun _ _ => rfl) (by rwa [Nat.zero_add]))⟩

end Rati.LogicalInduction.Branching.Display
