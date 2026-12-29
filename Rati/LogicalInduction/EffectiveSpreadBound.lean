/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveLoadCriterion
import Rati.LogicalInduction.EffectiveMovingExamples

/-!
# When one share per observation is affordable

The entire sequence of observed claims may have a common bound on
simultaneous losses even if individual claims never settle. The buyer
of one share a day enforces finite total discount. And the same budget
makes the test against feasible positions equivalent to ordinary summation.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Finset Reader

def BoundedLoss (W : WorldStream World) (eval : World → Φ → ℚ) (claim : ℕ → Φ) : Prop :=
  ∃ L : ℚ, 0 < L ∧ ∀ n, ∀ w ∈ W.atDay n, ∑ i ∈ range (n + 1), (1 - eval w (claim i)) ≤ L

variable {P : Market Φ ℚ}

theorem of_fresh (fresh : Fresh W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) :
    BoundedLoss W eval claim := by
  refine ⟨1, one_pos, fun n w hw => ?_⟩
  rw [sum_range_succ, sum_eq_zero (fun i hi => ?_), zero_add]
  · exact sub_le_self _ (unit w (W.anti (Nat.zero_le _) hw) _).1
  rw [fresh.one i w (W.anti (mem_range.mp hi) hw), sub_self]

noncomputable def buy (claim : ℕ → Φ) : Trader Φ ℚ :=
  fun n => Finsupp.single (claim n) 1

theorem buyer (claim : ℕ → Φ) (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (n : ℕ) :
    worldProfit P eval (buy claim) w n =
      (∑ i ∈ range (n + 1), (1 - P i (claim i))) -
      ∑ i ∈ range (n + 1), (1 - eval w (claim i)) := by
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [dayProfit, buy, portfolioProfit_single]
  ring

theorem BoundedLoss.finite (cap : BoundedLoss W eval claim)
    {v : World} (live : v ∈ W.limit) (unit : UnitPrices P)
    (safe : ¬ ExploitsStream W eval P (buy claim)) :
    FiniteCost (fun n => 1 - P n (claim n)) := by
  obtain ⟨L, pos, le⟩ := cap
  have nn (i : ℕ) : 0 ≤ 1 - P i (claim i) := sub_nonneg.mpr (unit _ _).2
  have low : BoundedBelowStream W eval P (buy claim) := by
    refine ⟨L, fun n w hw => ?_⟩
    rw [buyer]
    have cash : 0 ≤ ∑ i ∈ range (n + 1), (1 - P i (claim i)) :=
      sum_nonneg fun i _ => nn i
    linarith only [le n w hw, cash]
  have stop : ¬ UnboundedAboveStream W eval P (buy claim) := fun hit => safe ⟨low, hit⟩
  unfold UnboundedAboveStream at stop
  push Not at stop
  obtain ⟨M, bound⟩ := stop
  refine ⟨nn, max 0 (M + L), ?_⟩
  rintro (_ | n)
  · simp
  have hv := Set.mem_iInter.mp live n
  have upper := bound n v hv
  rw [buyer] at upper
  exact ((sub_le_iff_le_add.mp upper).trans (add_le_add_right (le n v hv) _)).trans
    (le_max_right ..)

/-- One positive constant stake witnesses the cost of every left endpoint. -/
theorem BoundedLoss.attack (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (lack : ¬ Moving.Windows s) :
    ∃ r : σ → Policy Φ, ∀ P : Market Φ ℚ,
      ExploitsStream W eval P (Moving.execute s claim r P) := by
  obtain ⟨L, pos, le⟩ := cap
  have width : Moving.Width W eval claim (fun _ => 1) := by
    refine ⟨fun _ => one_pos, fun _ => le_rfl, fun n w hw => ?_, fun n => ?_⟩
    · rw [sub_self]
      exact unit w (W.anti (Nat.zero_le _) hw) _
    rw [sub_self]
    exact zero n
  have stake : Load.Feasible W (Moving.normalized eval claim (fun _ => 1)) (fun _ => 1/L) := by
    refine ⟨fun _ => by positivity, fun n w hw => ?_⟩
    simp only [Moving.normalized, div_one, sub_sub_cancel, ← mul_sum, one_div, inv_mul_le_iff₀ pos]
    simpa using le n w hw
  apply Load.attack width
  rw [Moving.scale_one]
  rintro ⟨c, cp, hi, a, ⟨nn, M, bound⟩, dense⟩
  refine lack ⟨c, cp, hi, a, ⟨nn, L * M, fun n => ?_⟩, dense⟩
  have total := bound _ stake n
  rw [← mul_sum, one_div, inv_mul_le_iff₀ pos] at total
  exact total

end Rati.LogicalInduction.Universal.Effective.Spread
