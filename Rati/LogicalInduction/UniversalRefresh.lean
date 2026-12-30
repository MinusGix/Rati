/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalActivity

/-!
# A learner that stores the last reported price of each claim

On day i the learner publishes its table, obtains one new reading
and replaces just that entry for the next day. Bookkeeping on a
finite set of coordinates bounds the total cost of every update
by the initial discrepancy, the target's variation and twice the
observation error. The bound is independent of the horizon.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → ℕ → R} {P Q : Market ℕ R}
  {K V : R} {m n i : ℕ} {y z g : ℕ → R}

namespace Refresh

/-- The question on day i, using the same enumeration as `Probe.scan`. -/
def slot (i : ℕ) : ℕ := (Nat.unpair i).1

/-- Output before receiving today's reply. -/
def table (y : ℕ → R) : Market ℕ R
  | 0 => 0
  | i + 1 => Function.update (table y i) (slot i) (y i)

section
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem before (h : ∀ i < n, y i = z i) : table y n = table z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [table, table, h n (Nat.lt_succ_self _), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]

theorem causal : Probe.Causal (table (R := R)) :=
  fun _ _ _ h => before fun j hj => h j hj.le

theorem latest (y : ℕ → R) (i : ℕ) : table y (i + 1) (slot i) = y i := by
  simp [table]

theorem unasked (y : ℕ → R) {j : ℕ} (le : i ≤ j) : table y i j = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : slot i < j := (Nat.unpair_left_le i).trans_lt le
    rw [table, Function.update_of_ne h.ne', ih (by omega)]

theorem change (y : ℕ → R) (i : ℕ) :
    table y (i + 1) = table y i + Pi.single (slot i) (y i - table y i (slot i)) := by
  funext j
  by_cases h : j = slot i
  · subst j
    simp [latest]
  rw [table, Function.update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

end

/-- The absolute movement caused by one replacement. -/
def cost (y : ℕ → R) (i : ℕ) : R := |y i - table y i (slot i)|

/-- The discrepancy still to be paid for on F. -/
def debt (P : Market ℕ R) (y : ℕ → R) (F : Finset ℕ) (i : ℕ) : R :=
  ∑ j ∈ F, |P i j - table y i j|

private theorem step (F : Finset ℕ) (mem : slot i ∈ F)
    (err : |y i - P i (slot i)| ≤ g i) :
    debt P y F (i + 1) - debt P y F i + cost y i ≤
      (∑ j ∈ F, |P (i + 1) j - P i j|) + 2 * g i := by
  have each (j : ℕ) (_ : j ∈ F) :
      |P (i + 1) j - table y (i + 1) j| - |P i j - table y i j| +
        (if slot i = j then cost y i else 0) ≤
      |P (i + 1) j - P i j| + (if slot i = j then 2 * g i else 0) := by
    by_cases h : slot i = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, latest, cost]
      have a := abs_sub_le (P (i + 1) (slot i)) (P i (slot i)) (y i)
      rw [abs_sub_comm (P i (slot i)) (y i)] at a
      linarith [abs_sub_le (y i) (P i (slot i)) (table y i (slot i))]
    rw [ite_eq_right h, ite_eq_right h, table, Function.update_of_ne (Ne.symm h)]
    linarith [abs_sub_le (P (i + 1) j) (P i j) (table y i j)]
  simpa only [sum_add_distrib, sum_sub_distrib, sum_ite_eq, ite_eq_left mem, debt]
    using sum_le_sum each

private theorem start (h : ActivityBound W eval K) (live : (W.atDay m).Nonempty)
    (ok : Respects (W.atDay m) eval (P m)) (y : ℕ → R) (le : m ≤ n) :
    debt P y (range n) m ≤ K + ∑ j ∈ range m, |table y m j| := by
  have eq : ∑ j ∈ range m, |table y m j| = ∑ j ∈ range n, |table y m j| := by
    apply sum_subset (range_mono le)
    intro j _ hj
    simp [unasked y (le_of_not_gt (mt mem_range.mpr hj))]
  rw [eq]
  exact (sum_le_sum fun j (_ : j ∈ range n) => abs_sub (P m j) (table y m j)).trans
    (by rw [sum_add_distrib]; exact add_le_add (h.prices live ok _) le_rfl)

/-- Total updates through any horizon. A coordinate can be absent
from arbitrarily many consecutive rounds without affecting this bound. -/
theorem cost_bound (h : ActivityBound W eval K) (live : ∀ i, (W.atDay i).Nonempty)
    (ok : Respects (W.atDay m) eval (P m)) (var : VariationAt W eval P m V)
    (err : ∀ i, |y i - P i (slot i)| ≤ g i) (le : m ≤ n) :
    ∑ i ∈ Ico m n, cost y i ≤
      (K + ∑ j ∈ range m, |table y m j|) + 2 * K * V + 2 * ∑ i ∈ Ico m n, g i := by
  have charge := sum_le_sum fun i (hi : i ∈ Ico m n) =>
    step (range n) (mem_range.mpr ((Nat.unpair_left_le i).trans_lt (mem_Ico.mp hi).2)) (err i)
  rw [sum_add_distrib, sum_Ico_sub (debt P y (range n)) le, sum_add_distrib,
    ← mul_sum] at charge
  have last : 0 ≤ debt P y (range n) n := sum_nonneg fun _ _ => abs_nonneg _
  linarith [start h (live _) ok y le, h.changes (live n) var le (range n)]

/-- Whenever arbitrary unit-spread holdings have uniformly bounded
individual coefficients, the learner's update bill controls variation.
Here the coefficient bound is normalized to one. -/
theorem variation (h : ActivityBound W eval K)
    (readable : ∀ i (q : Portfolio ℕ R), Spread (W.atDay i) eval q 1 → ∀ j, |q j| ≤ 1)
    (live : ∀ i, (W.atDay i).Nonempty)
    (ok : Respects (W.atDay m) eval (P m)) (var : VariationAt W eval P m V)
    (err : ∀ i, |y i - P i (slot i)| ≤ g i)
    (budget : FiniteCost g) : FiniteVariation W eval (table y) := by
  obtain ⟨nn, E, paid⟩ := budget
  refine ⟨m, (K + ∑ j ∈ range m, |table y m j|) + 2 * K * V + 2 * E, ?_⟩
  intro n hn _ T width
  have total := (sum_le_sum_of_subset_of_nonneg
    (show Ico m n ⊆ range n from fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => nn i)).trans (paid n)
  refine (sum_le_sum ?_).trans ((cost_bound h live ok var err hn).trans ?_)
  · intro i hi
    rw [tick, change, value_add_left, add_sub_cancel_left, value_single_left, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (readable i _ (width i hi) _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left total zero_le_two)

end Refresh
end Rati.LogicalInduction.Universal
