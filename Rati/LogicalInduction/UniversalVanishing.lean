/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalSums

/-!
# Unbounded total cost with vanishing charges

An unbounded nonnegative budget contains a smaller budget whose individual
charges tend to zero, still with unbounded finite totals. The construction
needs only the current allowance and the amount spent so far. No limits of
partial sums or completeness of the field are required.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {g u : ℕ → R} {c : R}

/-- A bounded budget also bounds costs it dominates after a finite prefix. -/
theorem FiniteCost.of_eventually_le (hu : FiniteCost u) (nn : ∀ i, 0 ≤ g i)
    (tail : ∃ m, ∀ i ≥ m, g i ≤ u i) : FiniteCost g := by
  obtain ⟨m, later⟩ := tail
  obtain ⟨B, bound⟩ := hu.2
  refine ⟨nn, (∑ i ∈ range m, g i) + B, fun n => ?_⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right m n))
    (fun i _ _ => nn i)) ?_
  rw [← sum_range_add_sum_Ico g (le_max_left m n)]
  apply add_le_add le_rfl
  refine (sum_le_sum (fun i hi => later i (mem_Ico.mp hi).1)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => hu.1 i)).trans (bound _)

variable [Archimedean R]

/-- Clip each charge at c divided by one plus cumulative spending. The
fixed cap c may be arbitrarily small. If spending were bounded, the clip
level would stay positive and eventually all charges would pass unchanged. -/
theorem vanishing_minorant_capped (nn : ∀ i, 0 ≤ g i) (diverges : ¬ FiniteCost g)
    (pos : 0 < c) :
    ∃ u : ℕ → R, (∀ i, 0 ≤ u i ∧ u i ≤ g i) ∧ (∀ i, u i ≤ c) ∧
      (∀ ε : R, 0 < ε → ∃ m, ∀ i ≥ m, u i ≤ ε) ∧ ¬ FiniteCost u := by
  let y : ℕ → R := Nat.rec 0 fun i v => v + min (g i) (c / (1 + v))
  let u := fun i => min (g i) (c / (1 + y i))
  have step (i : ℕ) : y (i + 1) = y i + u i := rfl
  have nonneg (i : ℕ) : 0 ≤ y i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [step]
      exact add_nonneg ih (le_min (nn i) (div_nonneg pos.le (by positivity)))
  have denom (i) : 0 < 1 + y i := add_pos_of_pos_of_nonneg zero_lt_one (nonneg i)
  have low (i) : 0 ≤ u i := le_min (nn i) (div_nonneg pos.le (denom i).le)
  have mono : Monotone y :=
    monotone_nat_of_le_succ fun i => by rw [step]; exact le_add_of_nonneg_right (low i)
  have spent (i) : (∑ j ∈ range i, u j) = y i := by
    induction i with
    | zero => exact sum_range_zero _
    | succ i ih => rw [sum_range_succ, ih, step]
  have infinite : ¬ FiniteCost u := by
    intro hu
    obtain ⟨B, bound⟩ := hu.2
    have cap (i) : y i ≤ B := (spent i).symm.trans_le (bound i)
    have p := div_pos pos (lt_of_lt_of_le (denom 0) (add_le_add_right (cap 0) 1))
    obtain ⟨m, _, small⟩ := hu.small 0 (half_pos p)
    apply diverges
    refine hu.of_eventually_le nn ⟨m, fun i hi => ?_⟩
    have slack : u i < c / (1 + y i) :=
      ((small i hi).trans_lt (half_lt_self p)).trans_le
        (div_le_div_of_nonneg_left pos.le (denom i) (add_le_add_right (cap i) 1))
    exact le_of_not_gt fun less => (lt_irrefl (u i)) (lt_min less slack)
  refine ⟨u, fun i => ⟨low i, min_le_left ..⟩, fun i => ?_, ?_, infinite⟩
  · exact (min_le_right ..).trans
      (div_le_self pos.le (le_add_of_nonneg_right (nonneg i)))
  intro ε hε
  obtain ⟨m, hm⟩ : ∃ m, c / ε < y m := by
    by_contra! bounded
    exact infinite ⟨low, c / ε, fun i => (spent i).trans_le (bounded i)⟩
  refine ⟨m, fun i hi => (min_le_right ..).trans ((div_le_iff₀ (denom i)).mpr ?_)⟩
  rw [mul_comm]
  exact (div_le_iff₀ hε).mp ((hm.le.trans (mono hi)).trans (le_add_of_nonneg_left zero_le_one))

theorem vanishing_minorant (nn : ∀ i, 0 ≤ g i) (diverges : ¬ FiniteCost g) :
    ∃ u : ℕ → R, (∀ i, 0 ≤ u i ∧ u i ≤ g i) ∧
      (∀ ε : R, 0 < ε → ∃ m, ∀ i ≥ m, u i ≤ ε) ∧ ¬ FiniteCost u := by
  obtain ⟨u, bounds, _, rest⟩ := vanishing_minorant_capped nn diverges zero_lt_one
  exact ⟨u, bounds, rest⟩

end Rati.LogicalInduction.Universal
