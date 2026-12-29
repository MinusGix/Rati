/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonalColumn
import Rati.LogicalInduction.UniversalSums

/-!
# Clearing two groups of horizons

The price walk pays for all account resets and the spread itself.
The budget cost of a reset depends on the individual horizon alone.
Consequently each horizon restarts only finitely often.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset
open Horizon (scale scale_pos scale_le)

variable {i n : ℕ} {a b d : ℚ}

variable {x y x' y' : Column}

structure Cleared (x y : Column) (n : ℕ) (a b : ℚ) : Prop where
  boxL : Box a
  boxR : Box b
  validL : Valid x n a b
  validR : Valid y n a b
  cost : 8 * (bill x n (a + b) + bill y n (a + b)) + 1280 * (a + b) ≤ 0
  floorL : -30000 ≤ reaction x n (a + b)
  floorR : -30000 ≤ reaction y n (a + b)

/-- Only continuity in the other price is needed. -/
theorem clear (x y : ℚ → ℚ → Column) (n : ℕ)
    (valid : ∀ a, Box a → ∀ b, Box b → Valid (x a b) n a b ∧ Valid (y a b) n a b)
    (left : Vertical (fun a b => reaction (x a b) n (a + b)))
    (right : Vertical (fun b a => reaction (y a b) n (a + b))) :
    ∃ a b, Cleared (x a b) (y a b) n a b := by
  let E := fun a b => 8 * (bill (x a b) n (a + b) + bill (y a b) n (a + b)) + 1280 * (a + b)
  have pay (a) (ha : Box a) (b) (hb : Box b) :
      E a b ≤ (a + b) * (reaction (x a b) n (a + b) + reaction (y a b) n (a + b) + 11000) := by
    obtain ⟨l, r⟩ := valid a ha b hb
    unfold E
    linarith only [l.gain ha hb, r.gain ha hb, ha.1, hb.1]
  obtain ⟨a, ha, b, hb, paid, low, other⟩ :=
    exists_pair_of_margin (M := 0) (T := 30000) (by norm_num) (by norm_num)
      (fun a ha b hb => by
        obtain ⟨l, r⟩ := valid a ha b hb
        exact ⟨(l.high ha hb).trans (by norm_num), (r.high ha hb).trans (by norm_num)⟩)
      (fun a _ b _ edge => by
        simp [Valid.outer (x := x a b) (n := n) edge, Valid.outer (x := y a b) (n := n) edge])
      pay left right
  obtain ⟨l, r⟩ := valid a ha b hb
  exact ⟨a, b, ha, hb, l, r, paid, low, other⟩

theorem Cleared.pay (ok : Cleared x y n a b) (l : Follows x x' n (a + b))
    (r : Follows y y' n (a + b)) :
    bank x' (n + 1) + bank y' (n + 1) +
        (due x n (a + b) + due y n (a + b) + 32 * (a + b)) ≤
      bank x n + bank y n := by
  linarith only [ok.cost, l.cost ok.validL ok.boxL ok.boxR, r.cost ok.validR ok.boxL ok.boxR]

def cost (x y : Column) (n : ℕ) (d : ℚ) :=
  due x n d + due y n d + 32 * d

/-- A cost strictly below an account's prior rules out a reset. -/
theorem no_reset (le : i ≤ n) (low : due x n d < prior i) :
    ¬ (x i).Reset i d := by
  intro hit
  have bound : (x i).due i d ≤ due x n d :=
    single_le_sum (f := fun j => (x j).due j d) (fun j _ => Ticket.due_nn _ _ _)
      (mem_range.mpr (Nat.lt_succ_of_le le))
  rw [Ticket.due, ite_eq_left hit] at bound
  exact low.not_ge bound

/-- Bounds for each fixed horizon need not be uniform in that horizon. -/
theorem individual (ok : Valid x n a b) (ha : Box a) (hb : Box b)
    (floor : -30000 ≤ reaction x n (a + b)) (le : i ≤ n) (stay : ¬ (x i).Reset i (a + b)) :
    -(30272 / weight i) ≤ (x i).close := by
  let u (j : ℕ) := weight j * (16 + 1 / 16 * (x j).debit)
  have nn (j : ℕ) (hj : j ∈ range (n + 1)) :
      0 ≤ u j - (x j).reaction j (a + b) := by
    unfold u
    linarith only [(ok.books j (Nat.le_of_lt_succ (mem_range.mp hj))).high ha hb]
  have cap : ∑ j ∈ range (n + 1), u j ≤ 272 :=
    (ok.allowance (by norm_num : (0 : ℚ) ≤ 16) (by norm_num : (0 : ℚ) ≤ 1/16)).trans
      (by norm_num)
  have single := single_le_sum nn (mem_range.mpr (Nat.lt_succ_of_le le))
  have pos : 0 ≤ u i := mul_nonneg (weight_pos i).le (by linarith only [(x i).debit_nn])
  rw [sum_sub_distrib] at single
  have full : fade i (a + b) = 1 := fade_one (le_of_not_gt (not_or.mp stay).1)
  have eq : (x i).reaction i (a + b) = weight i * (x i).close := by
    rw [Ticket.reaction, full, mul_one]
  rw [eq] at single
  unfold reaction at floor
  rw [← neg_div, div_le_iff₀ (weight_pos i)]
  linarith only [pos, single, floor, cap]

variable {L R : ℕ → Column} {u v : ℕ → ℚ}

structure Run (L R : ℕ → Column) (u v : ℕ → ℚ) : Prop where
  closed : ∀ n, Cleared (L n) (R n) n (u n) (v n)
  left : ∀ n, Follows (L n) (L (n + 1)) n (u n + v n)
  right : ∀ n, Follows (R n) (R (n + 1)) n (u n + v n)

namespace Run

variable (ok : Run L R u v)
include ok

theorem finite : FiniteCost (fun n => cost (L n) (R n) n (u n + v n)) := by
  let total (n : ℕ) := bank (L n) n + bank (R n) n
  have pay (n : ℕ) : cost (L n) (R n) n (u n + v n) ≤ total n - total (n + 1) :=
    le_sub_iff_add_le'.mpr ((ok.closed n).pay (ok.left n) (ok.right n))
  refine ⟨fun n => ?_, total 0 + 6, fun n => ?_⟩
  · exact add_nonneg (add_nonneg (due_nn ..) (due_nn ..))
      (mul_nonneg (by norm_num) (add_nonneg (ok.closed n).boxL.1 (ok.closed n).boxR.1))
  have paid := sum_le_sum (s := range n) fun i _ => pay i
  rw [sum_range_sub' total] at paid
  have cap : -6 ≤ total n := by
    unfold total
    linarith only [(ok.closed n).validL.bank_low, (ok.closed n).validR.bank_low]
  linarith only [cap, paid]

/-- After a finite personal date both firms with horizon i run uninterrupted. -/
theorem uninterrupted (i : ℕ) :
    ∃ m ≥ i, ∀ n ≥ m, ¬ (L n i).Reset i (u n + v n) ∧ ¬ (R n i).Reset i (u n + v n) := by
  obtain ⟨m, le, quiet⟩ := ok.finite.small i (half_pos (prior_pos i))
  refine ⟨m, le, fun n hn => ?_⟩
  have hit := (quiet n hn).trans_lt (half_lt_self (prior_pos i))
  unfold cost at hit
  have nn := add_nonneg (ok.closed n).boxL.1 (ok.closed n).boxR.1
  exact ⟨no_reset (le.trans hn) (by linarith only [hit, nn, due_nn (R n) n (u n + v n)]),
    no_reset (le.trans hn) (by linarith only [hit, nn, due_nn (L n) n (u n + v n)])⟩

end Run

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
