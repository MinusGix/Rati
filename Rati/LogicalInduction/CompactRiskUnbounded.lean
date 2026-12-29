/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskObstruction

/-!
# Unbounded loss in one claim suffices for a day-zero obstruction

Even if the possible payoffs are unbounded below, the upper bound
of one lets a short seller fund a strictly positive number of shares
at any rational price. The same order works without any menu
restriction.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}


def BoundedLoss (W : WorldStream World) (eval : World → Φ → ℚ) :=
  ∀ j, ∃ K, ∀ w ∈ W.atDay 0, 1 - eval w j ≤ K

private def sale (j : Φ) : ExprStrategy Φ ℚ where
  day n := if n = 0 then
    ⟨[(j, .mul (.const (-1)) (.safeInv (.sub (.const 1) (.price 0 j))))]⟩
    else ⟨[]⟩
  causal n := by
    split <;> simp [DayStrategy.rank, ExpressibleFeature.rank]

private theorem sale_profit (P : Market Φ ℚ) (eval : World → Φ → ℚ) (j : Φ) (n : ℕ) (w : World) :
    worldProfit P eval ((sale j).toTrader P) w n =
      (P 0 j - eval w j) / max 1 (1 - P 0 j) := by
  unfold worldProfit
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.zero_lt_succ _))]
  · simp only [sale, dayProfit, ExprStrategy.toTrader, DayStrategy.toPortfolio,
      ite_true, List.foldr_cons, List.foldr_nil, add_zero, portfolioProfit_single,
      ExpressibleFeature.eval_sub, ExpressibleFeature.eval]
    ring
  intro i _ ne
  simp [sale, dayProfit, ExprStrategy.toTrader, DayStrategy.toPortfolio, ne]

theorem unbounded (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1)
    (bad : ¬ BoundedLoss W eval) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ ∀ P : Market Φ ℚ, ∀ B : ℚ,
      ∃ w ∈ W.atDay 0, B < worldProfit P eval (q.toTrader P) w 0 := by
  unfold BoundedLoss at bad
  push Not at bad
  obtain ⟨j, low⟩ := bad
  have pos (p : ℚ) : 0 < max 1 (1 - p) := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨sale j, fun P n w hw => ?_, fun P B => ?_⟩
  · rw [sale_profit, le_div_iff₀ (pos _)]
    linarith only [le_max_right (1 : ℚ) (1 - P 0 j), top w (W.anti (Nat.zero_le _) hw) j]
  obtain ⟨w, hw, high⟩ := low (1 - P 0 j + B * max 1 (1 - P 0 j))
  refine ⟨w, hw, ?_⟩
  rw [sale_profit, lt_div_iff₀ (pos _)]
  linarith only [high]

theorem unbounded_forces (top : ∀ w ∈ W.atDay 0, ∀ j, eval w j ≤ 1)
    (bad : ¬ BoundedLoss W eval) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ Forces W eval D q := by
  obtain ⟨q, fund, wins⟩ := unbounded top bad
  exact ⟨q, fund, fun B => ⟨1, fun P _ => ⟨0, Nat.zero_lt_one, wins P B⟩⟩⟩
end Risk

end Rati.LogicalInduction.Compact
