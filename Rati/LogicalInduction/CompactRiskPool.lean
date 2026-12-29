/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskPoolMix

/-!
# Forcing gains on previously confirmed claims

Whenever a confirmed claim cannot be priced arbitrarily close to one,
an order proportional to its pricing error has a guaranteed payoff
on the permitted quotes. The payoff is nonnegative on every market.
Arbitrarily late opportunities supply a single pooled strategy.
-/

namespace Rati.LogicalInduction.Compact.Risk

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {n : ℕ} {j : Φ}

/-- A single order on date n. Rank only depends on when the quote
is observed, even when the scale is arbitrarily large. -/
private def errorOrder (n : ℕ) (j : Φ) (scale : ℚ) : ExprStrategy Φ ℚ where
  day i :=
    if i = n then ⟨[(j, .mul (.const scale) (.sub (.const 1) (.price n j)))]⟩
    else ⟨[]⟩
  causal i := by
    split
    next eq => simp [DayStrategy.rank, ExpressibleFeature.rank, eq]
    exact Nat.zero_le _

private theorem error_gain (known : Known W eval (n, j)) (scale : ℚ)
    (P : Market Φ ℚ) (t : ℕ) (w : World) (live : w ∈ W.atDay t) :
    worldProfit P eval ((errorOrder n j scale).toTrader P) w t =
      if n ≤ t then scale * (1 - P n j)^2 else 0 := by
  have day (i : ℕ) : dayProfit P eval ((errorOrder n j scale).toTrader P) w i =
      if i = n then scale * (1 - P n j) * (eval w j - P n j) else 0 := by
    by_cases eq : i = n <;>
      simp [dayProfit, ExprStrategy.toTrader, errorOrder, eq, DayStrategy.toPortfolio,
        ExpressibleFeature.eval]
  simp only [worldProfit, day, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  split
  next late =>
    have eq : eval w j = 1 := known w (W.anti late live)
    rw [eq, pow_two, mul_assoc]
  rfl

/-- Only day-by-day existence of a world is needed for this attack. -/
theorem stale_of_live (existsWorld : ∀ n, (W.atDay n).Nonempty) (bad : ¬ Precise W eval D) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ Forces W eval D q := by
  unfold Precise at bad
  push Not at bad
  apply pool_of_delayed
  intro m B pos
  obtain ⟨n, late, j, known, δ, dp, gap⟩ := bad m
  let scale := (B + 1) / δ ^ 2
  have sn : 0 < scale := div_pos (by positivity) (pow_pos dp 2)
  refine ⟨errorOrder n j scale, fun P t w live => ?_, fun i early => ?_,
    n + 1, fun P fits => ?_⟩
  · rw [error_gain known scale P t w live]
    refine (by norm_num : (-1 : ℚ) ≤ 0).trans ?_
    split
    · positivity
    exact le_rfl
  · simp [errorOrder, (early.trans_le late).ne]
  obtain ⟨w, live⟩ := existsWorld n
  refine ⟨n, Nat.lt_succ_self _, w, live, ?_⟩
  rw [error_gain known scale P n w live, ite_eq_left le_rfl]
  have bound : δ ^ 2 ≤ (1 - P n j) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ dp.le (gap _ (fits n j)).le 2
  calc
    B < B + 1 := lt_add_one B
    _ = scale * δ ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 dp.ne')).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left bound sn.le

theorem stale (h : Model W eval) (bad : ¬ Precise W eval D) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ Forces W eval D q :=
  stale_of_live h.live bad

end Rati.LogicalInduction.Compact.Risk
