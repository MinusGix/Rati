/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderPast

/-!
# A past-only rule cannot reliably flag small discounts

When a forecast first reaches each successively smaller threshold, stake
twice as much as at the previous trigger. If the actual discounts on
these dates stay within any fixed factor of the predictions, the total
cost stays bounded. Thus a market can simultaneously frustrate every
member of a prescribed countable family, including forecasts that
abstain on days selected using earlier prices.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal

open Finset OpenFrontier

/-- Whenever arbitrarily low predictions recur, even a fixed positive
multiple of the prediction underestimates the discount on arbitrarily
late dates with arbitrarily low predictions. -/
def Underestimates (P : Market ℕ ℚ) (a : Forecaster) : Prop :=
  (∀ ε : ℚ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, realized a P n ≤ ε) →
    ∀ ε : ℚ, 0 < ε → ∀ c : ℚ, 0 < c → ∀ m : ℕ, ∃ n ≥ m,
      realized a P n ≤ ε ∧ c * realized a P n < discount P n

private def threshold (k : ℕ) : ℚ := (1 / 4) ^ k

/-- Number of thresholds met before today. -/
private def count (a : Forecaster) : (n : ℕ) → (Fin n → ℕ → ℚ) → ℕ
  | 0, _ => 0
  | n + 1, h =>
    let prior := fun i : Fin n => h i.castSucc
    let k := count a n prior
    if a n prior ≤ threshold k then k + 1 else k

private def stake (a : Forecaster) : Forecaster := fun n h =>
  if a n h ≤ threshold (count a n h) then 2 ^ count a n h else 0

private def level (a : Forecaster) (P : Market ℕ ℚ) (n : ℕ) : ℕ := count a n (fun i => P i.val)

variable {a : Forecaster} {P : Market ℕ ℚ} {A : Set Forecaster}

private theorem step (a : Forecaster) (P : Market ℕ ℚ) (n : ℕ) :
    level a P (n + 1) =
      if realized a P n ≤ threshold (level a P n) then level a P n + 1 else level a P n := rfl

private theorem mono (a : Forecaster) (P : Market ℕ ℚ) : Monotone (level a P) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [step]
  split <;> omega

private theorem reaches
    (low : ∀ ε : ℚ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, realized a P n ≤ ε)
    (k : ℕ) : ∃ n, k ≤ level a P n := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨m, start⟩ := ih
    obtain ⟨n, late, hit⟩ := low (threshold k) (by unfold threshold; positivity) m
    have ready := start.trans (mono a P late)
    rcases ready.eq_or_lt with eq | lt
    · refine ⟨n + 1, ?_⟩
      rw [step, ← eq, ite_eq_left hit]
    exact ⟨n, lt⟩

private theorem size (a : Forecaster) (P : Market ℕ ℚ) (n : ℕ) :
    realized (stake a) P n =
      if realized a P n ≤ threshold (level a P n) then 2 ^ level a P n else 0 := rfl

private theorem grow
    (low : ∀ ε : ℚ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, realized a P n ≤ ε) :
    ¬ ∃ B : ℚ, ∀ n, realized (stake a) P n ≤ B := by
  rintro ⟨B, cap⟩
  obtain ⟨k, large⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℚ) < 2)
  have bound (n) : level a P n ≤ k := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [step]
      split
      · next hit =>
        have small := cap n
        rw [size, ite_eq_left hit] at small
        exact lt_of_not_ge fun le =>
          large.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) le).trans small)
      exact ih
  obtain ⟨n, high⟩ := reaches low (k + 1)
  exact (Nat.not_succ_le_self k) (high.trans (bound n))

private theorem stake_nn (a : Forecaster) (P : Market ℕ ℚ) (n : ℕ) :
    0 ≤ realized (stake a) P n := by
  rw [size]
  split <;> positivity

private theorem misses (nn : ∀ n, 0 ≤ discount P n)
    (bound : FiniteCost (fun n => realized (stake a) P n * discount P n) →
      ∃ B : ℚ, ∀ n, realized (stake a) P n ≤ B) :
    Underestimates P a := by
  intro low ε positive c pos m
  by_contra! capped
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one positive (by norm_num : (1 / 4 : ℚ) < 1)
  obtain ⟨j, ready⟩ := reaches low k
  let balance (n : ℕ) := -(2 * c * (1 / 2 : ℚ) ^ level a P n)
  have charge (n) (hn : max m j ≤ n) : realized (stake a) P n * discount P n ≤
      balance (n + 1) - balance n := by
    unfold balance
    rw [size, step]
    split
    · next hit =>
      have near : threshold (level a P n) ≤ ε :=
        (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (ready.trans (mono a P ((le_max_right ..).trans hn)))).trans small.le
      have upper := (capped n ((le_max_left ..).trans hn) (hit.trans near)).trans
        (mul_le_mul_of_nonneg_left hit pos.le)
      calc
        _ ≤ (2 : ℚ) ^ level a P n * (c * threshold (level a P n)) :=
          mul_le_mul_of_nonneg_left upper (by positivity)
        _ = c * (1 / 2 : ℚ) ^ level a P n := by
          rw [mul_left_comm, threshold, ← mul_pow]
          norm_num
        _ = _ := by rw [pow_succ]; ring
    simp
  apply grow low
  apply bound
  refine FiniteCost.of_tail (m := max m j) (d := -balance (max m j))
    (fun i => mul_nonneg (stake_nn _ _ i) (nn i)) fun n hn => ?_
  refine (sum_le_sum (fun i hi => charge i (mem_Ico.mp hi).1)).trans ?_
  rw [sum_Ico_sub balance hn]
  have neg : balance n ≤ 0 := neg_nonpos.mpr (by positivity)
  linarith only [neg]

/-- One market limits the discounted stakes of all rational combinations
of the specified rules. Every such rule that keeps predicting arbitrarily
small discounts also misses by arbitrarily large factors. -/
theorem past_forecast_exists (family : A.Countable) :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      FiniteCost (discount P) ∧ BoundedStakes (positions A) P ∧
      ∀ a ∈ positions A, Underestimates P a := by
  have countable := positions_countable family
  obtain ⟨P, core, safe, _, cost, bound⟩ :=
    past_span_exists (countable.union (countable.image stake))
  have included {b : Forecaster} (hb : b ∈ positions A) :
      b ∈ positions ((positions A : Set Forecaster) ∪ stake '' (positions A : Set Forecaster)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (.inl hb))
  refine ⟨P, core, safe, cost, fun a ha => bound a (included ha), fun a ha => ?_⟩
  apply misses cost.1
  exact bound _ (Submodule.subset_span (Set.mem_insert_of_mem _ (.inr ⟨a, ha, rfl⟩)))
    (stake_nn a P)

/-- Decide whether to select a date using only earlier price vectors. -/
abbrev Selector := (n : ℕ) → (Fin n → ℕ → ℚ) → Bool

abbrev chosen (s : Selector) (P : Market ℕ ℚ) (n : ℕ) : Prop :=
  s n (fun i => P i.val) = true

private def restrict (s : Selector) (a : Forecaster) : Forecaster :=
  fun n h => if s n h then a n h else 1

/-- Even with a separate rule to select dates, no forecast that gets
arbitrarily small on those dates is a reliable eventual upper bound
there. Both the selector and the forecast may adapt to the entire past. -/
theorem past_selection_exists {S : Set Selector} (selectors : S.Countable)
    (family : A.Countable) :
    ∃ P : Market ℕ ℚ, Complete.SatisfiesCompleteLIA bits bitPayoff P ∧
      IsLogicalInductorStream bits bitPayoff (schedules ℕ) P ∧
      FiniteCost (discount P) ∧ BoundedStakes (positions A) P ∧
      ∀ s ∈ S, ∀ a ∈ positions A,
        (∀ ε : ℚ, 0 < ε → ∀ m : ℕ, ∃ n ≥ m, chosen s P n ∧ realized a P n ≤ ε) →
        ∀ ε : ℚ, 0 < ε → ∀ c : ℚ, 0 < c → ∀ m : ℕ, ∃ n ≥ m,
          chosen s P n ∧ realized a P n ≤ ε ∧ c * realized a P n < discount P n := by
  have countable := positions_countable family
  have tests := (selectors.prod countable).image fun p => restrict p.1 p.2
  obtain ⟨P, core, safe, cost, bound, fails⟩ := past_forecast_exists (countable.union tests)
  refine ⟨P, core, safe, cost, fun a ha =>
    bound a (Submodule.subset_span (Set.mem_insert_of_mem _ (.inl ha))), ?_⟩
  intro s hs a ha low ε pos c hc m
  have missed := fails (restrict s a) (Submodule.subset_span
    (Set.mem_insert_of_mem _ (.inr ⟨(s, a), ⟨hs, ha⟩, rfl⟩)))
  have eq (n) : realized (restrict s a) P n = if chosen s P n then realized a P n else 1 := rfl
  have cheap (δ : ℚ) (hd : 0 < δ) (k : ℕ) : ∃ n ≥ k, realized (restrict s a) P n ≤ δ := by
    obtain ⟨n, late, pick, small⟩ := low δ hd k
    exact ⟨n, late, by rwa [eq, ite_eq_left pick]⟩
  obtain ⟨n, late, small, high⟩ :=
    missed cheap (min ε (1 / 2)) (by positivity) c hc m
  rw [eq] at small high
  split at small
  · next pick =>
    refine ⟨n, late, pick, small.trans (min_le_left ..), ?_⟩
    rwa [ite_eq_left pick] at high
  exact absurd (small.trans (min_le_right ..)) (by norm_num)

end Rati.LogicalInduction.Universal.Effective.Diagonal
