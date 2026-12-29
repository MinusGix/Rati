/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalSignedAnchor
import Rati.LogicalInduction.UniversalCardinality

/-!
# All safe prices can agree while a claim remains unresolved

Over any incomplete Archimedean price field, all safe price paths on
the signed dyadic stream approach zero. Yet the first singleton always
has spread one. This gives a counterexample over the rationals with
countably many worlds, unit-bounded payoffs and uncountably many claims.
The conclusion persists if the zero profile survives all dates.

If the price of the first singleton exceeds the remaining variation
budget in absolute value, orient today's prices by its sign. The prices
of all other singletons then have uniform positive dyadic lower bounds.
Since every binary subseries also has a price, the field would be complete.
-/

namespace Rati.LogicalInduction.Universal.Signed

open Rati.LogicalInduction.Universal.Dyadic Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  {P Q : Market Claim R} {i : ℕ} {V K : R}

/-- The first singleton cannot command a price larger than the entire
remaining variation budget, unless the field is order-complete. -/
theorem anchor_bound (gap : ¬ HasSuprema R) (var : VariationAt stream (payoff R) P i V)
    (deep : ∀ n ≥ i, Centered (stream.atDay n) (payoff R) (P n) K) :
    |P i (atom 0)| ≤ V := by
  by_contra! high
  let c : R := if 0 ≤ P i (atom 0) then 1 else -1
  have one : |c| = 1 := by unfold c; split <;> simp
  have orient : c * P i (atom 0) = |P i (atom 0)| := by
    unfold c
    split
    · simp [abs_of_nonneg ‹_›]
    · simp [abs_of_neg (lt_of_not_ge ‹_›)]
  apply gap
  refine complete_of_series (p := c • P i) (inv_pos.mpr (sub_pos.mpr high)) ?_ ?_ ?_
  · intro k
    have bound : |c * (P i (atom k) - radius R k * P i (atom 0))| ≤ radius R k * V := by
      rw [abs_mul, one, one_mul]
      exact singleton_ratio var deep k
    rw [le_inv_mul_iff₀ (sub_pos.mpr high), Pi.smul_apply, smul_eq_mul, ← orient]
    linarith only [(abs_le.mp bound).1]
  · intro k
    refine (le_abs_self _).trans ?_
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, one, one_mul]
    exact singleton (deep i le_rfl) k
  intro x n
  rw [← value_remainder, value_smul_left, abs_mul, one, one_mul]
  exact truncation (deep i le_rfl) x n

/-- A single variation budget bounds every claim, at the same date. -/
theorem price_bound (gap : ¬ HasSuprema R) (var : VariationAt stream (payoff R) P i V)
    (deep : ∀ n ≥ i, Centered (stream.atDay n) (payoff R) (P n) K) (x : Claim) :
    |P i x| ≤ 4 * V := by
  have base := anchor_bound gap var deep
  have nn := (abs_nonneg _).trans base
  have bits (k : ℕ) : |P i (atom k)| ≤ 4 * V * radius R (k + 1) := by
    have approx := singleton_ratio var deep k
    have small : |radius R k * P i (atom 0)| ≤ radius R k * V := by
      rw [abs_mul, abs_of_pos (radius_pos _)]
      exact mul_le_mul_of_nonneg_left base (radius_pos _).le
    have tri := abs_sub_le (P i (atom k)) (radius R k * P i (atom 0)) 0
    rw [sub_zero, sub_zero] at tri
    rw [← twice R k] at tri approx small
    linarith only [approx, small, tri]
  have prefix_bound (n : ℕ) : |partialPrice (P i) x n| ≤ 4 * V := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    refine le_trans (sum_le_sum (g := fun k => 4 * V * radius R (k + 1)) ?_) ?_
    · intro k _
      split
      · exact bits k
      · rw [abs_zero]
        exact mul_nonneg (by positivity) (radius_pos _).le
    rw [← mul_sum]
    apply mul_le_of_le_one_right (by positivity)
    simpa [Dyadic.eval] using (Dyadic.unit (R := R) (range n) (fun _ => true)).2
  by_contra! high
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr high) (by norm_num : (1 / 2 : R) < 1)
  have tail := truncation (deep i le_rfl) x n
  rw [value_remainder] at tail
  have tri := abs_sub_le (P i x) (partialPrice (P i) x n) 0
  rw [sub_zero, sub_zero] at tri
  apply small.not_ge
  change |P i x| - 4 * V ≤ radius R n
  linarith only [tri, prefix_bound n, tail]

theorem approaches_zero (gap : ¬ HasSuprema R)
    (safe : IsLogicalInductorStream stream (payoff R) Set.univ P) :
    Approaches stream (payoff R) P 0 := by
  apply approaches_of_claims live safe (zero_safe R)
  intro x ε pos
  obtain ⟨a, _, _, deep⟩ := depth_of_li safe
  obtain ⟨m, hm, var⟩ := (variation_of_li safe).small a (by positivity : 0 < ε / 4)
  refine ⟨m, fun i hi => ?_⟩
  have bound := price_bound gap (var.later hi) (fun n hn => deep n (hm.trans (hi.trans hn))) x
  rw [mul_div_cancel₀ ε (by norm_num : (4 : R) ≠ 0)] at bound
  simpa using bound

theorem approaches (gap : ¬ HasSuprema R)
    (psafe : IsLogicalInductorStream stream (payoff R) Set.univ P)
    (qsafe : IsLogicalInductorStream stream (payoff R) Set.univ Q) :
    Approaches stream (payoff R) P Q :=
  (approaches_zero gap psafe).trans (approaches_zero gap qsafe).symm

/-- Keeping the zero profile forever gives a singleton limit and
preserves agreement of all safe prices. -/
theorem anchored_approaches (gap : ¬ HasSuprema R)
    (psafe : IsLogicalInductorStream anchored (payoff R) Set.univ P)
    (qsafe : IsLogicalInductorStream anchored (payoff R) Set.univ Q) :
    Approaches anchored (payoff R) P Q := by
  intro ε pos
  obtain ⟨m, near⟩ := approaches gap (safe_of_anchored psafe) (safe_of_anchored qsafe) ε pos
  exact ⟨m, fun i hi q d nn width =>
    near i hi q d nn (width.mono (fun _ hw => Or.inr hw))⟩

/-- A live stream over the rationals with safe zero prices. Every pair
of safe markets approaches each other while a unit-spread claim stays open. -/
theorem rational_counterexample :
    Countable Scenario ∧ ¬ Countable Claim ∧
    (∀ n, (stream.atDay n).Nonempty) ∧ (∀ w x, |payoff ℚ w x| ≤ 1) ∧
    IsLogicalInductorStream stream (payoff ℚ) Set.univ 0 ∧ ¬ Resolves stream (payoff ℚ) ∧
    ∀ P Q, IsLogicalInductorStream stream (payoff ℚ) Set.univ P →
      IsLogicalInductorStream stream (payoff ℚ) Set.univ Q → Approaches stream (payoff ℚ) P Q := by
  have gap : ¬ HasSuprema ℚ := fun complete => no_market (exists_iff_complete.mpr complete)
  exact ⟨inferInstance, not_countable_claims, live, unit ℚ, zero_safe ℚ, not_resolves ℚ,
    fun _ _ => approaches gap⟩

end Rati.LogicalInduction.Universal.Signed
