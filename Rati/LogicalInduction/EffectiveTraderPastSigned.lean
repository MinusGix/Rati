/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderDiagonal

/-!
# A pathwise criterion for signed diagonal positions

Settlement on the all-true world bounds cumulative costs. The unresolved
last bit can always settle at zero as well, which limits reinvestment.
Once discounts have bounded total, exploitation by a signed position
is equivalent to funding an unbounded nonnegative gap below a fixed
ceiling. Nothing here requires computability of either sequence.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal

open Finset OpenFrontier

variable {P : Market ℕ ℚ} {a : ℕ → ℚ}

/-- One daily share forces finite total discount. -/
theorem finite_of_one (nn : ∀ i, 0 ≤ discount P i)
    (safe : ¬ ExploitsStream bits bitPayoff P (orders 1)) : FiniteCost (discount P) := by
  have low (n) : 0 ≤ mark (discount P) 1 (n + 1) :=
    sum_nonneg fun i _ => mul_nonneg zero_le_one (nn i)
  have risk : BoundedBelowStream bits bitPayoff P (orders 1) := by
    refine ⟨1, (marks_iff P 1 (-1 ≤ ·)).mpr fun n => ?_⟩
    simp only [Pi.one_apply]
    exact ⟨by linarith only [low n], by linarith only [low n]⟩
  have cap : ¬ UnboundedAboveStream bits bitPayoff P (orders 1) := fun big => safe ⟨risk, big⟩
  unfold UnboundedAboveStream at cap
  push Not at cap
  obtain ⟨C, high⟩ := cap
  have bound (n) := ((marks_iff P 1 (· ≤ C)).mp high n).1
  refine ⟨nn, C, ?_⟩
  rintro (_ | n)
  · simpa using (low 0).trans (bound 0)
  simpa [mark] using bound n

/-- The complementary position has bounded cost exactly when its
discounted losses stay bounded. The long-position bound supplies the
ceiling for any exploiter, even if its orders change sign. -/
theorem exploits_iff_gap (cost : FiniteCost (discount P)) :
    ExploitsStream bits bitPayoff P (orders a) ↔
      ∃ M : ℚ, 0 ≤ M ∧ (∀ n, 0 ≤ M - a n) ∧
        FiniteCost (fun n => (M - a n) * discount P n) ∧
        ¬ ∃ C : ℚ, ∀ n, M - a n ≤ C := by
  constructor
  · rintro ⟨⟨B, risk⟩, big⟩
    have both := (marks_iff P a (-B ≤ ·)).mp risk
    obtain ⟨M, nn, long⟩ := long_bound (a := a) (B := B) cost
      (fun n => by linarith only [(both n).2])
    obtain ⟨D, cap⟩ := cost.2
    have credit (n) : ∑ i ∈ range n, M * discount P i ≤ M * D := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (cap n) nn
    refine ⟨M, nn, fun i => sub_nonneg.mpr (long i), ?_, ?_⟩
    · refine ⟨fun i => mul_nonneg (sub_nonneg.mpr (long i)) (cost.1 i),
        M * D + |B|, fun n => ?_⟩
      have floor : -|B| ≤ mark (discount P) a n := by
        cases n with
        | zero => simp [mark]
        | succ k => exact (neg_le_neg (le_abs_self B)).trans (both k).1
      simp only [sub_mul, sum_sub_distrib]
      unfold mark at floor
      linarith only [credit n, floor]
    rintro ⟨C, bound⟩
    obtain ⟨n, w, hw, gain⟩ := big (M * D + |C|)
    have high : mark (discount P) a (n + 1) ≤ M * D :=
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (long i) (cost.1 i)).trans (credit _)
    rw [profit P a n hw] at gain
    split at gain <;> linarith only [gain, high, bound n, nn, le_abs_self C, abs_nonneg C]
  rintro ⟨M, nn, long, paid, unbounded⟩
  obtain ⟨D, cap⟩ := paid.2
  have low (n) : -D ≤ mark (discount P) a (n + 1) := by
    have credit : 0 ≤ ∑ i ∈ range (n + 1), M * discount P i :=
      sum_nonneg fun i _ => mul_nonneg nn (cost.1 i)
    have h := cap (n + 1)
    simp only [sub_mul, sum_sub_distrib] at h
    unfold mark
    linarith only [credit, h]
  refine ⟨⟨D + M, (marks_iff P a (-(D + M) ≤ ·)).mpr fun n =>
    ⟨by linarith only [low n, nn], by linarith only [low n, long n]⟩⟩, ?_⟩
  by_contra capped
  unfold UnboundedAboveStream at capped
  push Not at capped
  obtain ⟨C, high⟩ := capped
  have bound := (marks_iff P a (· ≤ C)).mp high
  exact unbounded ⟨M + C + D, fun n => by linarith only [low n, (bound n).2]⟩

end Rati.LogicalInduction.Universal.Effective.Diagonal
