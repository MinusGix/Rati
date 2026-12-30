/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDelaySignedPrices

/-!
# Forecasts that cannot be extended despite full market existence

Each feasible full quote must eventually price the second row at zero.
Bounded variation upgrades this statement to a bound uniform in both
date and column. The safe dictionary forecast prices every entry in
that row at one quarter. Thus even a fixed dictionary claim can separate
it from the restriction of a given safe full market.
-/

namespace Rati.LogicalInduction.Universal.Delayed.Signed

open Finset

noncomputable section

variable {i : ℕ} {p : Full → ℚ} {P : Market Full ℚ}

/-- Global absolute bounds on the unsigned model remain true after
adding both signs. The rational subseries obstruction still applies. -/
theorem second_row_zero (ok : Respects (stream.atDay i) payoff p) :
    ∃ N, ∀ j ≥ N, p (.inl (.inl (1, j))) = 0 := by
  apply Delayed.second_row_zero_of_bounds
  intro q b bound
  have both (w : State) : |value (payoff w) q| ≤ b :=
    (absolute Delayed.payoff w q).trans_le (bound w.1)
  refine abs_le.mpr ⟨ok _ _ (fun w _ => (abs_le.mp (both w)).1) (live i), ?_⟩
  have high := ok (-q) (-b) (fun w _ => by
    rw [value_neg, neg_le_neg_iff]
    exact (abs_le.mp (both w)).2) (live i)
  rwa [value_neg, neg_le_neg_iff] at high

private theorem width (i j : ℕ) :
    Spread (stream.atDay i) report (Finsupp.single (.inl (1, j)) 1) 2 := by
  have bound (w : State) : |report w (.inl (1, j))| ≤ 1 := by
    rw [report, signed, Pi.smul_apply, smul_eq_mul, abs_mul]
    split <;> simpa [Delayed.report, Scenario.entries] using (w.1.bounded.cut w.1.size).bound 1 j
  intro w _ v _
  rw [value_single, value_single, one_mul, one_mul]
  linarith [(abs_le.mp (bound w)).2, (abs_le.mp (bound v)).1]

/-- On every safe full market the entire late part of the second row
stays uniformly small after one sufficiently late date. -/
theorem row_tail (safeP : IsLogicalInductorStream stream payoff Set.univ P)
    {ε : ℚ} (pos : 0 < ε) :
    ∃ n j, ∀ i ≥ n, ∀ k ≥ j, |Dictionary.read P books i (.inl (1, k))| ≤ ε := by
  obtain ⟨m, ok⟩ := (daily_of_safe safeP).feasible
  have restricted := Dictionary.safe_read safeP books
  rw [reduced] at restricted
  obtain ⟨n, hn, small⟩ := (variation_of_li restricted).small m (half_pos pos)
  obtain ⟨j, free⟩ := second_row_zero (ok n hn)
  refine ⟨n, j, fun i hi k hk => ?_⟩
  have eq : Dictionary.read P books n (.inl (1, k)) = 0 := by
    rw [Dictionary.read, books, value_single, one_mul]
    exact free k hk
  have lim := small.distance hi (live i) (by norm_num : (0 : ℚ) < 2) (width n k)
  rw [value_single, value_single, one_mul, one_mul, eq, sub_zero] at lim
  linarith

/-- A gap on every sufficiently late column persists on all later dates. -/
theorem gap (safeP : IsLogicalInductorStream stream payoff Set.univ P) :
    ∃ n j, ∀ i ≥ n, ∀ k ≥ j,
      1/8 ≤ |Dictionary.read P books i (.inl (1, k)) - market i (.inl (1, k))| := by
  obtain ⟨n, j, lim⟩ := row_tail safeP (by norm_num : (0 : ℚ) < 1/8)
  refine ⟨n, j, fun i hi k hk => ?_⟩
  rw [second_price]
  apply le_trans _ (neg_le_abs _)
  linarith [(abs_le.mp (lim i hi k hk)).2]

/-- No restriction of a safe full market can agree asymptotically with
this safe book market, even though the full zero market is safe. -/
theorem no_lift : ¬ ∃ P, IsLogicalInductorStream stream payoff Set.univ P ∧
    Approaches stream (Dictionary.payoff payoff books) (Dictionary.read P books) market := by
  rintro ⟨P, safeP, near⟩
  obtain ⟨n, j, far⟩ := gap safeP
  rw [reduced] at near
  obtain ⟨m, close⟩ := near (1/32) (by norm_num)
  have lim := close (max m n) (le_max_left ..) _ 2 (by norm_num) (width _ j)
  rw [value_single, value_single, one_mul, one_mul] at lim
  linarith [far (max m n) (le_max_right ..) j le_rfl]

theorem never_spans : ¬ Dictionary.Recurrent stream payoff books :=
  fun rep => no_lift (rep.lift live (unrestricted_iff.mp zero_safe).1
    (persists_of_safe zero_safe) safe_books)

/-- Exact eventual copies of every claim and safe prices in both
languages still leave a safe dictionary forecast without an extension. -/
theorem separation :
    (∀ i, (stream.atDay i).Nonempty) ∧
    (∀ w ∈ stream.atDay 0, ∀ x, |payoff w x| ≤ 15) ∧
    Dictionary.EventuallySpans stream payoff books ∧ ¬ Dictionary.Recurrent stream payoff books ∧
    IsLogicalInductorStream stream payoff Set.univ 0 ∧
    IsLogicalInductorStream stream (Dictionary.payoff payoff books) Set.univ market ∧
    ¬ ∃ P, IsLogicalInductorStream stream payoff Set.univ P ∧
      Approaches stream (Dictionary.payoff payoff books) (Dictionary.read P books) market :=
  ⟨live, fun _ hw => bounded hw, eventuallySpans, never_spans, zero_safe, safe_books, no_lift⟩

end
end Rati.LogicalInduction.Universal.Delayed.Signed
