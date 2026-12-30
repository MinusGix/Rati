/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreBasis

/-!
# Giving every score a positive weight

On day t only the first t+1 terms of the mixture are active. A
bounded mixture controls each score. With a common controlling loss
one can also choose coefficients to bound the mixture in terms of
that loss, uniformly over all unit streams and all horizons.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f g x : ℕ → R} {w : ℕ → ℕ → R} {i j k m n : ℕ}
variable {a : ℕ → R}

structure Positive (a : ℕ → R) : Prop where
  pos : ∀ i, 0 < a i
  bound : ∀ n, ∑ i ∈ range n, a i ≤ 1

def blend (a : ℕ → R) (w : ℕ → ℕ → R) (t : ℕ) :=
  ∑ i ∈ range (t+1), a i * w i t

theorem Positive.valid (p : Positive a) (h : Weights w) : UnitRange (blend a w) :=
  fun _ => ⟨sum_nonneg fun _ _ => mul_nonneg (p.pos _).le (h _ _).1,
    (sum_le_sum fun i _ => mul_le_of_le_one_right (p.pos i).le (h _ _).2).trans (p.bound _)⟩

theorem Positive.covers (p : Positive a) (h : Weights w) (unit : UnitRange x)
    (ok : Pass (blend a w) x) : PassAll w x := by
  intro i
  apply (FiniteCost.scale ok (inv_pos.mpr (p.pos i)).le).of_eventually_le
    (fun t => mul_nonneg (h i t).1 (unit t).1)
  refine ⟨i, fun t le => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀' (p.pos i), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (unit t).1
  exact single_le_sum (f := fun j => a j * w j t)
    (fun _ _ => mul_nonneg (p.pos _).le (h _ _).1) (mem_range.mpr (Nat.lt_succ_of_le le))

/-- A finite-horizon guarantee with a single nonnegative constant. -/
structure Budget (f g : ℕ → R) (L : R) : Prop where
  nn : 0 ≤ L
  cap : ∀ x, UnitRange x → ∀ n,
    ∑ t ∈ range n, g t * x t ≤ L * ((∑ t ∈ range n, f t * x t) + 1)

theorem Controls.budget (nn : ∀ t, 0 ≤ f t) (control : Controls f g) :
    ∃ L, Budget f g L := by
  obtain ⟨C, cp, _, B, budget⟩ := control
  have bp : 0 ≤ B := by simpa using budget 0
  refine ⟨C + B, add_nonneg cp bp, fun x unit n => ?_⟩
  let A := ∑ t ∈ range n, f t * x t
  have ap : 0 ≤ A := sum_nonneg fun _ _ => mul_nonneg (nn _) (unit _).1
  have le := sum_le_sum (s := range n) fun t _ => Score.compare unit f g C t
  rw [sum_add_distrib, ← mul_sum] at le
  have upper : ∑ t ∈ range n, g t * x t ≤ C * A + B :=
    le.trans (add_le_add le_rfl (budget _))
  change _ ≤ (C + B) * (A + 1)
  linarith only [upper, cp, mul_nonneg bp ap]

theorem Budget.controls {L : R} (ok : Budget f g L) : Controls f g := by
  let x (t) : R := if g t ≤ L * f t then 0 else 1
  have unit : UnitRange x := by intro t; unfold x; split <;> simp
  have eq (t) : max 0 (g t - L * f t) = g t * x t - L * (f t * x t) := by
    unfold x
    split
    next le => simp [max_eq_left (sub_nonpos.mpr le)]
    next gt => simp [max_eq_right (sub_nonneg.mpr (not_le.mp gt).le)]
  refine ⟨L, ok.nn, fun _ => le_max_left .., L, fun n => ?_⟩
  simp only [eq, sum_sub_distrib, ← mul_sum]
  linarith only [ok.cap x unit n]

def portion (B : ℕ → R) (i : ℕ) := (price R i / 2) / (B i + 1)

theorem allocate (h : Weights w) (nn : ∀ t, 0 ≤ f t) {B : ℕ → R}
    (budgets : ∀ i, Budget f (w i) (B i)) :
    Positive (portion B) ∧ Budget f (blend (portion B) w) 1 := by
  let r (i : ℕ) := price R i / 2
  have pos (i) : 0 < r i := half_pos (price_positive _)
  have bound (n) : ∑ i ∈ range n, r i ≤ 1 := by
    unfold r
    rw [← sum_div]
    linarith only [price_cap (R := R) n]
  let a := portion B
  have bp (i) : 0 < B i + 1 := add_pos_of_nonneg_of_pos (budgets i).nn zero_lt_one
  have positive (i) : 0 < a i := div_pos (pos i) (bp i)
  have tiny (i) : a i ≤ r i :=
    div_le_self (pos i).le (le_add_of_nonneg_left (budgets i).nn)
  refine ⟨⟨positive, fun n => (sum_le_sum fun _ _ => tiny _).trans (bound n)⟩,
    zero_le_one, fun x unit n => ?_⟩
  rw [one_mul]
  let A := (∑ t ∈ range n, f t * x t) + 1
  have ap : 0 ≤ A :=
    add_nonneg (sum_nonneg fun _ _ => mul_nonneg (nn _) (unit _).1) zero_le_one
  have cost (i) : ∑ t ∈ range n, a i * (w i t * x t) ≤ r i * A := by
    have small : a i * B i ≤ r i :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (positive i).le).trans_eq
        (div_mul_cancel₀ _ (bp i).ne')
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left ((budgets i).cap x unit n) (positive i).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right small ap
  have each (t) (lt : t ∈ range n) :
      blend a w t * x t ≤ ∑ i ∈ range n, a i * (w i t * x t) := by
    simp only [blend, sum_mul, mul_assoc]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp lt))
      fun i _ _ => mul_nonneg (positive i).le (mul_nonneg (h i t).1 (unit t).1)
  apply (sum_le_sum each).trans
  rw [sum_comm]
  refine (sum_le_sum fun i _ => cost i).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left ap (bound n)

theorem coefficients (h : Weights w) (nn : ∀ t, 0 ≤ f t)
    (control : ∀ i, Controls f (w i)) :
    ∃ a, Positive a ∧ ∀ x, UnitRange x → ∀ n,
      ∑ t ∈ range n, blend a w t * x t ≤ (∑ t ∈ range n, f t * x t) + 1 := by
  choose B law using fun i => (control i).budget nn
  obtain ⟨p, ok⟩ := allocate h nn law
  exact ⟨_, p, fun x unit n => by simpa only [one_mul] using ok.cap x unit n⟩

end Score

end Rati.LogicalInduction.Compact
