/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalLookahead

/-!
# A funded benchmark from future evidence

At time i take any world still live after at least i+1 blocks of contraction.
Each tick then costs at most 2⁻ⁱ on a unit order. The resulting benchmark
can fund every sequence of unit orders. Its own safety against arbitrary
schedules depends on the additional geometric condition of depth.

This is an existence construction. It asserts no effectivity or causal
access to future evidence.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {K B V d : R} {L m n t : ℕ} {T : Trader Φ R}


/-- No bound on the payoff set or countability of its coordinates is needed. -/
theorem Contracts.forward (h : Contracts W eval) (live : ∀ n, (W.atDay n).Nonempty) :
    ∃ Q : Market Φ R, (∀ i, ∃ w ∈ W.atDay i, Q i = eval w) ∧
      FiniteVariation W eval Q := by
  obtain ⟨f, rule⟩ := h.horizon
  obtain ⟨Q, sample⟩ := samples_exist live eval f
  refine ⟨Q, fun i => ?_, rule.variation half_cost sample⟩
  obtain ⟨w, hw, eq⟩ := sample i
  exact ⟨w, W.anti (rule.later i) hw, eq⟩

/-- There is a path funding unit orders exactly when ranges contract. -/
theorem exists_dailyFunding_iff [Archimedean R] (live : ∀ n, (W.atDay n).Nonempty) :
    (∃ Q, DailyFunding W eval Q) ↔ Contracts W eval := by
  constructor
  · rintro ⟨_, fund⟩
    obtain ⟨_, _, _, cap⟩ := inventory_of_funding fund
    exact contracts_of_inventory cap
  intro h
  obtain ⟨Q, fit, finite⟩ := h.forward live
  refine ⟨Q, h.funding_of_variation finite (a := 0) ?_⟩
  intro i _ q d _ wide w hw
  obtain ⟨z, hz, eq⟩ := fit i
  rw [eq]
  linarith only [wide z hz w hw]


/-- To test overnight moves, hold the unfavorable sign of each
portfolio for one night, at half scale. Even the turnovers have
spread at most one. -/
theorem DailyFunding.variation (fund : DailyFunding W eval P) : FiniteVariation W eval P := by
  obtain ⟨m, B, _, low⟩ := fund
  refine ⟨m, B+B, ?_⟩
  rintro n hn ⟨w, hw⟩ T orders
  let H : Trader Φ R := fun i => if i ∈ Ico m n then
      (1/2 : R) • (if 0 ≤ tick P i (T i) then -T i else T i) else 0
  have inactive (i) (off : i ∉ Ico m n) : H i = 0 := ite_eq_right off
  have width (i) : Spread (W.atDay i) eval (H i) (1/2) := by
    unfold H
    split
    · next hi =>
        have half := orders i hi
        split
        · simpa only [mul_one] using half.neg.smul (1/2) (by norm_num)
        · simpa only [mul_one] using half.smul (1/2) (by norm_num)
    intro _ _ _ _
    simp
  have daily : UnitOrders W eval (rebalance H) := by
    rintro (_ | i)
    · exact fun a ha b hb => (width 0 a ha b hb).trans (by norm_num)
    rw [rebalance, sub_eq_add_neg]
    convert (width (i+1)).add ((width i).mono (W.anti (Nat.le_succ i))).neg using 1
    norm_num
  have before (i) (hi : i < m) : H i = 0 :=
    inactive _ fun h => hi.not_ge (mem_Ico.mp h).1
  have floor := low _ (rebalance_quiet before) daily n w hw
  have shift (i) (hi : i ∈ Ico m n) :
      tick P i (H i) = -(1/2) * |tick P i (T i)| := by
    rw [show H i = _ from ite_eq_left hi, tick_smul]
    split
    · next pos => rw [tick_neg, abs_of_nonneg pos]; ring
    · next neg => rw [abs_of_neg (lt_of_not_ge neg)]; ring
  rw [accounting, inactive n (by simp), portfolioProfit_zero, add_zero,
    ← sum_range_add_sum_Ico _ hn, sum_eq_zero (s := range m) (fun i hi => by
      rw [before _ (mem_range.mp hi), tick_zero]), zero_add,
    sum_congr rfl shift, ← mul_sum] at floor
  linarith only [floor]

theorem DailyFunding.safe_iff [Archimedean R] (fund : DailyFunding W eval P) :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Depth W eval P := by
  rw [unrestricted_iff, and_iff_left fund.variation]

end Rati.LogicalInduction.Universal
