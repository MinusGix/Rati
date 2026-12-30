/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactCatalogue

/-!
# A countable family as one finite expression per date

Only the first n+1 components have started on date n. This makes
the pooled order a legal expression and every wealth calculation
a finite sum. The weights are fixed and strictly positive.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Catalogue

open Profile (Bits Path)
open Profile.Syntax (Feature Legal code Code)
open OpenFrontier Universal.Effective
open Diagonal (orders discount mark)
open Existence.Language

variable {m n i j k : ℕ} {S : Menu} {P Q : Path} {H : ℕ → Text}

def weight (i : ℕ) := (1 / 2 : ℚ) ^ (i+1)

theorem positive (i) : 0 < weight i := by unfold weight; positivity

theorem budget (n : ℕ) : ∑ i ∈ range n, weight i ≤ 1 := by
  have eq (m : ℕ) : ∑ i ∈ range m, weight i = 1 - (1 / 2 : ℚ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, ih, weight, pow_succ]
      ring
  rw [eq]
  exact sub_le_self _ (by positivity)

def combine (f : Text) : ℕ → Feature
  | 0 => .const 0
  | k+1 => .add (combine f k) (.mul (.const (weight k)) (f k))

def mix (H : ℕ → Text) (n : ℕ) := combine (fun i => H i n) (n+1)

theorem rank (ok : ∀ i, Legal (H i)) : Legal (mix H) := by
  intro n
  suffices ∀ k, (combine (fun i => H i n) k).rank ≤ n from this (n+1)
  intro k
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => exact max_le ih (max_le (Nat.zero_le _) (ok k n))

theorem eval (f : Text) (k : ℕ) (P : Path) :
    (combine f k).eval P = ∑ i ∈ range k, weight i * (f i).eval P := by
  induction k with
  | zero => simp [combine, ExpressibleFeature.eval]
  | succ k ih => rw [sum_range_succ, ← ih]; rfl

theorem order_value (idle : ∀ i, Dormant i (H i)) (P : Path) (le : j ≤ n) :
    (mix H j).eval P = ∑ i ∈ range (n+1), weight i * (H i j).eval P := by
  rw [mix, eval]
  refine sum_subset (range_mono (Nat.succ_le_succ le)) fun i _ miss => ?_
  have before := Nat.lt_of_succ_le (Nat.le_of_not_lt (mt mem_range.mpr miss))
  rw [idle i P j before, mul_zero]

theorem balance (idle : ∀ i, Dormant i (H i)) (P : Path) (n : ℕ) :
    mark (discount P) (fun j => (mix H j).eval P) (n+1) =
      ∑ i ∈ range (n+1), weight i * mark (discount P) (fun j => (H i j).eval P) (n+1) := by
  simp only [mark, mul_sum]
  rw [sum_comm (s := range (n+1)) (t := range (n+1))]
  refine sum_congr rfl fun j mem => ?_
  rw [order_value idle P (Nat.le_of_lt_succ (mem_range.mp mem)), sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc ..

theorem profits (idle : ∀ i, Dormant i (H i)) (P : Path) (n : ℕ) (w : Bits)
    (live : w ∈ bits.atDay n) :
    worldProfit P bitPayoff (order (mix H) P) w n =
      ∑ i ∈ range (n+1), weight i * worldProfit P bitPayoff (order (H i) P) w n := by
  simp only [order, Diagonal.profit _ _ n live, balance idle, order_value idle P (le_refl n)]
  split <;> simp [mul_sub, sum_sub_distrib]

end Catalogue

end Rati.LogicalInduction.Compact
