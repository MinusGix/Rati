/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadCost
import Rati.LogicalInduction.EffectiveLoadRenewal
import Rati.LogicalInduction.EffectiveMovingExamples

/-!
# Thresholds and binary digits under overlapping exposure

Only the small positive thresholds matter. They are now charged
against feasible purchases, so several dates can share the cost.
Renewal ensures that the exclusions shrink to zero. In particular,
the criteria for a fixed signal and for binary digits carry over
unchanged whenever the risk budget renews.
-/

namespace Rati.LogicalInduction.Universal.Effective.Load

open Finset
open Reader (threshold digit)
open Moving (scale dense_threshold_iff)

variable {σ World : Type*} {W : WorldStream World} {pay : World → ℕ → ℚ}
  {s : ℕ → ℚ → σ} {a b t u : ℕ → ℚ}

theorem Cost.of_eventually_le (cost : Cost W pay a) (h : OpenDays W pay)
    (nn : ∀ i, 0 ≤ b i) (tail : ∃ m, ∀ i ≥ m, b i ≤ a i) : Cost W pay b := by
  obtain ⟨m, late⟩ := tail
  obtain ⟨pos, B, bound⟩ := cost
  refine ⟨nn, (∑ i ∈ range m, b i) + B, fun x hx n => ?_⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_right m n))
    fun i _ _ => mul_nonneg (hx.1 i) (nn i)) ?_
  rw [← sum_range_add_sum_Ico _ (le_max_left m n)]
  refine add_le_add (sum_le_sum fun i _ => mul_le_of_le_one_left (nn i) (hx.le_one h i)) ?_
  refine le_trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (late i (mem_Ico.mp hi).1) (hx.1 i)) ?_
  exact (sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_range.mpr (mem_Ico.mp hi).2)
    (fun i _ _ => mul_nonneg (hx.1 i) (pos i))).trans (bound x hx _)

theorem Windows.of_moving (h : OpenDays W pay) (win : Moving.Windows s) :
    Windows W pay s := by
  obtain ⟨c, pos, le, d, cost, dense⟩ := win
  exact ⟨c, pos, le, d, Cost.of_finiteCost h cost, dense⟩

/-- A threshold between zero and the right endpoint must be excluded
by moving the left endpoint at least that far. -/
theorem windows_threshold_iff (h : OpenDays W pay) (t : ℕ → ℚ) :
    Windows W pay (threshold t) ↔ ∃ c : ℚ, 0 < c ∧
      Cost W pay (fun n => if 0 < t n ∧ t n < c then t n else 0) := by
  constructor
  · rintro ⟨c, pos, _, a, cost, dense⟩
    refine ⟨c, pos, cost.of_eventually_le h (fun n => ?_) ⟨0, fun n _ => ?_⟩⟩
    · split
      · next ht => exact ht.1.le
      exact le_rfl
    split
    · next ht => exact ((dense_threshold_iff t n (a n) c).mp (dense n)).resolve_right ht.2.not_ge
    exact cost.1 n
  rintro ⟨c, pos, cost⟩
  refine ⟨min c 1, lt_min pos one_pos, min_le_right .., _, cost,
    fun n => (dense_threshold_iff t n _ _).mpr ?_⟩
  by_cases small : t n < c
  · left
    rcases le_or_gt (t n) 0 with nonpos | positive
    · exact nonpos.trans (cost.1 n)
    exact (ite_eq_left ⟨positive, small⟩).ge
  exact .inr ((min_le_left ..).trans (le_of_not_gt small))

theorem windows_vanishing_threshold_iff (h : OpenDays W pay) (nn : ∀ n, 0 ≤ t n)
    (vanish : ∀ ε : ℚ, 0 < ε → ∃ m, ∀ n ≥ m, t n ≤ ε) :
    Windows W pay (threshold t) ↔ Cost W pay t := by
  constructor
  · intro win
    obtain ⟨c, pos, _, a, cost, dense⟩ := win
    obtain ⟨m, late⟩ := vanish _ (half_pos pos)
    refine cost.of_eventually_le h nn ⟨m, fun n hn => ?_⟩
    exact ((dense_threshold_iff t n (a n) c).mp (dense n)).resolve_right
      ((late n hn).trans_lt (half_lt_self pos)).not_ge
  exact fun cost => ⟨1, one_pos, le_rfl, t, cost,
    fun n => (dense_threshold_iff t n _ _).mpr (.inl le_rfl)⟩

theorem windows_scale_threshold_iff (h : OpenDays W pay) (t : ℕ → ℚ)
    (pos : ∀ n, 0 < u n) :
    Windows W pay (scale (threshold t) u) ↔ ∃ c : ℚ, 0 < c ∧ Cost W pay
      (fun n => if 0 < t n / u n ∧ t n / u n < c then t n / u n else 0) := by
  rw [Moving.scale_threshold t pos, windows_threshold_iff h]

/-- A feasible purchase on just one date tests that date's exclusion
against the uniform tail bound. -/
theorem Windows.eventually_dense (win : Windows W pay s) (h : OpenDays W pay)
    (renew : Renews W pay) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∀ a : ℚ, 0 < a →
      ∃ m, ∀ n ≥ m, ∃ b, Signal.DenseAnswer (s n) a c b := by
  obtain ⟨c, pos, le, d, cost, hits⟩ := win
  refine ⟨c, pos, le, fun a ha => ?_⟩
  obtain ⟨m, _, late⟩ := (cost.tails h renew).pointwise h 0 ha
  refine ⟨m, fun n hn => ?_⟩
  have small : d n ≤ a := late n hn
  obtain ⟨b, dense⟩ := hits n
  exact ⟨b, fun l r al => dense l r (small.trans_lt al)⟩

theorem windows_constant_iff (h : OpenDays W pay) (renew : Renews W pay) (f : ℚ → σ) :
    Windows W pay (fun _ => f) ↔ Signal.Interior f := by
  refine ⟨fun win => ?_, fun rich => Windows.of_moving h ((Moving.windows_constant_iff f).mpr rich)⟩
  obtain ⟨c, pos, le, hits⟩ := win.eventually_dense h renew
  refine ⟨c, pos, le, fun a ha _ => ?_⟩
  obtain ⟨m, later⟩ := hits a ha
  exact later m le_rfl

theorem windows_scale_digit_iff (h : OpenDays W pay) (renew : Renews W pay)
    (k : ℕ → ℕ) (pos : ∀ n, 0 < u n) :
    Windows W pay (scale (fun n => digit (k n)) u) ↔
      BddAbove (Set.range fun n => (2 : ℚ) ^ (k n + 1) * u n) := by
  constructor
  · intro win
    obtain ⟨c, cp, _, dense⟩ := win.eventually_dense h renew
    exact Moving.scale_digit_bound k pos (half_pos cp).le (half_lt_self cp) (dense _ (half_pos cp))
  exact fun bound => Windows.of_moving h ((Moving.windows_scale_digit_iff k pos).mpr bound)

theorem windows_digit_iff (h : OpenDays W pay) (renew : Renews W pay) (k : ℕ → ℕ) :
    Windows W pay (fun n => digit (k n)) ↔ BddAbove (Set.range k) := by
  have pos : ∀ _n : ℕ, 0 < (1 : ℚ) := fun _ => zero_lt_one
  have eq := (windows_scale_digit_iff h renew k pos).trans
    (Moving.windows_scale_digit_iff k pos).symm
  rw [Moving.scale_one] at eq
  exact eq.trans (Moving.windows_digit_iff k)

end Rati.LogicalInduction.Universal.Effective.Load
