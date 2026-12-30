/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRecallBound

/-!
# Trading a single remembered bit

When active, buy one share at a low opening or sell one at a high
opening, then close the position at the next quote. A multiplier
drops when a closing quote deviates from the midpoint. This dependence
on forbidden prices is needed only for the global loss guarantee.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Recall

open Announcement Announcement.Branch
open Game (Strategy)

variable {P Q R S : Market Unit ℚ} {U : Set ℕ} {z : Strategy Unit}
  {J : Library Unit} {k n t : ℕ} {p : Unit → ℚ} {x : (Unit → ℚ) → ℚ}

def gate (p : Unit → ℚ) := max 0 (1 - 2 * |p () - 1/2|)

def stake (P : Market Unit ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => stake P k * gate (P (2 * k + 1))

def side (p : Unit → ℚ) := 2 - 4 * p ()

open scoped Classical in
noncomputable def size (U : Set ℕ) (P : Market Unit ℚ) (k : ℕ) :=
  if k ∈ U then side (P (2 * k)) else 0

noncomputable def shares (U : Set ℕ) (P : Market Unit ℚ) (t : ℕ) :=
  if t % 2 = 0 then stake P (t/2) * size U P (t/2)
  else stake P (t/2 + 1) * (-size U P (t/2))

noncomputable def trade (U : Set ℕ) : Strategy Unit :=
  fun P t => Finsupp.single () (shares U P t)

theorem opening (U : Set ℕ) (P : Market Unit ℚ) (k) :
    shares U P (2 * k) = stake P k * size U P k := by simp [shares]

theorem closing (U : Set ℕ) (P : Market Unit ℚ) (k) :
    shares U P (2 * k + 1) = stake P (k + 1) * (-size U P k) := by
  rw [shares, ite_eq_right (by omega), show (2 * k + 1)/2 = k by omega]

theorem usual (fit : Panel.Fits menus P) (k) : stake P k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stake, ih, closed.mp (fit _)]
    norm_num [gate, middle]

theorem remembers (U : Set ℕ) : Remembers U (trade U) := by
  intro P Q hp hq t now past
  unfold trade
  rcases parity t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [opening, opening, usual hp, usual hq]
    simp only [size, now]
  rw [closing, closing, usual hp, usual hq]
  by_cases hk : k ∈ U
  · simp only [size, past k hk (Nat.lt_succ_self _)]
  simp only [size, ite_eq_right hk]

def Written (t : ℕ) (f : Market Unit ℚ → ℚ) :=
  ∃ e : ExpressibleFeature Unit ℚ, e.rank ≤ t ∧ ∀ P, e.eval P = f P

theorem write {n t : ℕ} (expr : Scalar Unit x) (le : n ≤ t) :
    Written t (fun P => x (P n)) := by
  obtain ⟨e, he, eq⟩ := expr.compile n
  exact ⟨e, he.trans le, eq⟩

theorem Written.mul {f g : Market Unit ℚ → ℚ} (l : Written t f) (r : Written t g) :
    Written t (fun P => f P * g P) := by
  obtain ⟨e, he, eq⟩ := l
  obtain ⟨d, hd, same⟩ := r
  exact ⟨.mul e d, max_le he hd, fun P => congrArg₂ (· * ·) (eq P) (same P)⟩

theorem written_gate : Scalar Unit gate :=
  (Scalar.const 0).max ((Scalar.const 1).sub
    ((Scalar.const 2).mul (((Scalar.price ()).sub (.const _)).abs)))

theorem written_stake (le : 2 * k ≤ t + 1) : Written t (fun P => stake P k) := by
  induction k with
  | zero => exact ⟨.const 1, Nat.zero_le _, fun _ => rfl⟩
  | succ k ih =>
    exact (ih (by omega)).mul (write (n := 2 * k + 1) written_gate (by omega))

theorem written_size (U : Set ℕ) (le : 2 * k ≤ t) : Written t (fun P => size U P k) := by
  by_cases hk : k ∈ U
  · simp only [size, ite_eq_left hk]
    exact write (x := side) ((Scalar.const 2).sub ((Scalar.const 4).mul (.price ()))) le
  simp only [size, ite_eq_right hk]
  exact ⟨.const 0, Nat.zero_le _, fun _ => rfl⟩

theorem written_shares (U : Set ℕ) (t) : Written t (fun P => shares U P t) := by
  rcases parity t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [opening]
    exact (written_stake (by omega)).mul (written_size U le_rfl)
  simp only [closing]
  have neg : Written (2 * k + 1) (fun _ => -1) :=
    ⟨.const (-1), Nat.zero_le _, fun _ => rfl⟩
  have other := neg.mul (written_size U (Nat.le_succ _))
  simp only [neg_one_mul] at other
  exact (written_stake (k := k+1) (by omega)).mul other

theorem compiled (U : Set ℕ) : Code (trade U) := by
  intro t
  obtain ⟨e, rank, eq⟩ := written_shares U t
  obtain ⟨s, size, run⟩ := (Bid.fixed (Finsupp.single () (1:ℚ))).compile t
  refine ⟨s.scale e, DayStrategy.rank_scale_le _ _ rank size, fun P => ?_⟩
  rw [DayStrategy.toPortfolio_scale, eq, run]
  simp [trade, Finsupp.smul_single]

end Recall

end Rati.LogicalInduction.Compact
