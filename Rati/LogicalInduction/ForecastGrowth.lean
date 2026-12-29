/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastCriterion

/-!
# The same growth rates at the same dates

Compare funded wealth to any time-dependent envelope. The forward
conversion loses at most a factor two times initial capital. For the
reverse, average the two live marks to recover opening capital on the
same day. The envelope need not be monotone or even computable.
-/

namespace Rati.LogicalInduction.Forecast

open Universal BitCost

def MarketRate (x : Path) (r : ℕ → ℚ) : Prop :=
  ∀ T ∈ desks x, ∀ B : ℚ, 0 < B →
    (∀ n, ∀ w ∈ (live x).atDay n, -B ≤ worldProfit (fair x) payoff T w n) →
    ∃ K : ℚ, 0 ≤ K ∧ ∀ n, ∀ w ∈ (live x).atDay n,
      B + worldProfit (fair x) payoff T w n ≤ K * r n

def ForecastRate (x : Path) (r : ℕ → ℚ) : Prop :=
  ∀ f : Rule, Fast f → Proper f →
    ∃ K : ℚ, 0 ≤ K ∧ ∀ n, capital coin f (past x n) ≤ K * r n

variable {x : Path} {r : ℕ → ℚ} {F : Desk} {B : ℚ}

theorem dominate
    (floor : ∀ n, ∀ w ∈ (live x).atDay n, -B ≤ worldProfit (fair x) payoff (run F x) w n)
    {n : ℕ} {w : Path} (hw : w ∈ (live x).atDay n) :
    B + worldProfit (fair x) payoff (run F x) w n ≤
      2 * (B * capital coin (recover F B) (past x n)) := by
  rw [book_capital (risk_iff.mp floor)]
  exact peak_le (risk_iff.mp floor) hw

theorem growth_iff : MarketRate x r ↔ ForecastRate x r := by
  constructor
  · intro hm f hf good
    let q := invest coin f
    have mem : wager x q ∈ desks x := wagers_subset x ⟨q, fast_invest fast_coin hf, rfl⟩
    have eq (n : ℕ) (w : Path) (h : w ∈ (live x).atDay n) :
        1 + worldProfit (fair x) payoff (wager x q) w n =
          capital coin f (past x n ++ [w n]) := by
      rw [wager_mark (fair_quotes x) _ h]
      exact financed coin_interior _ _
    have floor (n : ℕ) (w : Path) (h : w ∈ (live x).atDay n) :
        -1 ≤ worldProfit (fair x) payoff (wager x q) w n := by
      linarith [eq n w h, capital_nonneg coin_interior good (past x n ++ [w n])]
    obtain ⟨K, hK, high⟩ := hm _ mem 1 zero_lt_one floor
    refine ⟨K, hK, fun n => ?_⟩
    have bound (b : Bool) : capital coin f (past x n ++ [b]) ≤ K * r n := by
      obtain ⟨w, hw, e⟩ := possible x n b
      rw [← e, ← eq n w hw]
      exact high _ _ hw
    have avg := (capital_game coin_interior good).fair (past x n)
    unfold coin at avg ⊢
    exact (show capital (fun _ => 1/2) f (past x n) ≤ _ by
      have h := bound true
      have k := bound false
      unfold coin at h k
      linarith)
  · rintro hf _ ⟨F, hF, rfl⟩ B hB floor
    obtain ⟨K, hK, bound⟩ := hf _ (fast_recover hF B) (recover_proper F B)
    refine ⟨2 * (B*K), by positivity, fun n w hw => (dominate floor hw).trans ?_⟩
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound n) hB.le) (by norm_num)

theorem constant_iff : MarketRate x (fun _ => 1) ↔ Safe x := by
  rw [growth_iff, safe_iff_prediction]
  constructor
  · intro h f hf good win
    obtain ⟨K, _, bound⟩ := h f hf good
    obtain ⟨n, hn⟩ := win K
    exact hn.not_ge (by simpa using bound n)
  · intro safe f hf good
    have h := safe f hf good
    unfold Wins at h
    push Not at h
    obtain ⟨M, hm⟩ := h
    exact ⟨M, (capital_nonneg coin_interior good _).trans (hm 0), fun n => by simpa using hm n⟩

end Rati.LogicalInduction.Forecast
