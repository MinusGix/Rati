/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScoreBlock
import Rati.LogicalInduction.CompactProfileRows

/-!
# Encoding a binary history by finite sets of later dates

Set the loss to one at every date covered by an active input bit.
The sets may overlap. Charging a date more than once only increases
the upper bound. Conversely, a bounded loss cannot contain sets
of mass one arbitrarily far into its tail.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Profile

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {f g x : ℕ → R} {w : ℕ → ℕ → R} {i j k m n : ℕ}
variable {u v : Bits} {F : ℕ → Finset ℕ}

def mask (R : Type*) [Field R] (u : Bits) (t : ℕ) : R := if u t then 1 else 0

theorem mask_unit (u : Bits) : UnitRange (mask R u) := by
  intro t
  unfold mask
  split <;> simp

def expand (F : ℕ → Finset ℕ) (u : Bits) (t : ℕ) : Bool :=
  decide (∃ j ∈ range t, t ∈ F j ∧ u j = true)

theorem early (F : ℕ → Finset ℕ) : Past (expand F) := by
  intro u v n eq
  rw [Bool.eq_iff_iff, expand, expand, decide_eq_true_eq, decide_eq_true_eq]
  exact exists_congr fun j => and_congr_right fun h => by rw [eq j (mem_range.mp h)]

def charge (f : ℕ → R) (F : ℕ → Finset ℕ) (u : Bits) (j : ℕ) :=
  if u j then ∑ t ∈ F j, f t else 0

theorem affordable (nn : ∀ t, 0 ≤ f t) (ok : FiniteCost (charge f F u)) :
    Pass f (mask R (expand F u)) := by
  obtain ⟨_, B, cap⟩ := ok
  refine ⟨fun t => mul_nonneg (nn t) (mask_unit _ t).1, B, fun n => ?_⟩
  let bill (t j : ℕ) := if t ∈ F j ∧ u j = true then f t else 0
  have cost (t) (lt : t ∈ range n) :
      f t * mask R (expand F u) t ≤ ∑ j ∈ range n, bill t j := by
    have pos (j) (_ : j ∈ range n) : 0 ≤ bill t j := by
      unfold bill
      split
      · exact nn _
      exact le_rfl
    unfold mask
    split
    next yes =>
      rw [mul_one]
      obtain ⟨j, mem, good⟩ := of_decide_eq_true yes
      have le := single_le_sum pos (mem_range.mpr ((mem_range.mp mem).trans (mem_range.mp lt)))
      simpa only [bill, ite_eq_left good] using le
    rw [mul_zero]
    exact sum_nonneg pos
  refine (sum_le_sum cost).trans ?_
  rw [sum_comm]
  refine (sum_le_sum ?_).trans (cap n)
  intro j _
  by_cases yes : u j = true
  · simp only [bill, yes, and_true, charge, ite_true, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun _ _ _ => nn _)
  simp [bill, charge, yes]

theorem eventually_small [Archimedean R]
    (after : ∀ j t, t ∈ F j → j < t) (ok : Pass f (mask R (expand F u))) :
    ∃ N, ∀ j ≥ N, u j = true → (∑ t ∈ F j, f t) < 1 := by
  obtain ⟨nn, B, cap⟩ := ok
  obtain ⟨N, _, small⟩ := quiet_tail nn cap 0 (show (0 : R) < 1 / 2 by norm_num)
  refine ⟨N, fun j late yes => ?_⟩
  let M := max j ((F j).sup id + 1)
  have below : F j ⊆ Ico j M := fun t mem =>
    mem_Ico.mpr ⟨(after j t mem).le,
      (Nat.lt_succ_of_le (le_sup (f := id) mem)).trans_le (le_max_right ..)⟩
  have eq (t) (mem : t ∈ F j) : f t = f t * mask R (expand F u) t := by
    have hit : expand F u t = true := decide_eq_true
      ⟨j, mem_range.mpr (after _ _ mem), mem, yes⟩
    simp [mask, hit]
  rw [sum_congr rfl eq]
  exact lt_of_le_of_lt ((sum_le_sum_of_subset_of_nonneg below fun _ _ _ => nn _).trans
    (small j late M (le_max_left ..))) (by norm_num)

def price (R : Type*) [Field R] (n : ℕ) : R := (1 / 2 : R) ^ n

theorem price_positive (n : ℕ) : 0 < price R n := by unfold price; positivity

theorem price_cap (n : ℕ) : ∑ j ∈ range n, price R j ≤ 2 := by
  have eq : ∑ j ∈ range n, price R j + 2 * price R n = 2 := by
    induction n with
    | zero => simp [price]
    | succ n ih =>
      rw [sum_range_succ, show price R (n+1) = price R n * (1 / 2) from pow_succ _ n]
      linarith only [ih]
  linarith only [eq, price_positive (R := R) n]

theorem price_cost : FiniteCost (price R) :=
  ⟨fun t => (price_positive t).le, 2, price_cap⟩

end Score

end Rati.LogicalInduction.Compact
