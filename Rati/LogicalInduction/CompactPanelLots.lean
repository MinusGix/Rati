/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelCriterion

/-!
# Expressing scaled portfolios and a local obstruction

A single order timed at a prescribed date can test for unbounded
upside on a position bounded from below. An expressible reciprocal
keeps its mark above minus one on every market. No restrictions on
the price rows or payoff bounds are required.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}


open Language (positions amount_positions quote_rank quote_value order order_rank)

private theorem portfolio_ext {h k : Portfolio Φ ℚ} (eq : ∀ p, value p h = value p k) :
    h = k := by
  classical
  ext j
  have same (q : Portfolio Φ ℚ) :
      value (fun i => if i = j then 1 else 0) q = q j := by
    simp only [value, Finsupp.sum, mul_ite, mul_one, mul_zero, sum_ite_eq',
      Finsupp.mem_support_iff]
    split <;> simp_all
  rw [← same, eq, same]

/-- A causal expression for an arbitrary finite portfolio with
a scalar multiplier chosen from the price history. -/
theorem script (T : Trader Φ ℚ) (x : ℕ → ExpressibleFeature Φ ℚ)
    (rank : ∀ n, (x n).rank ≤ n) :
    ∃ z : ExprStrategy Φ ℚ, (∀ n, T n = 0 → (z.day n).orders = []) ∧
      ∀ P n, z.toTrader P n = (x n).eval P • T n := by
  refine ⟨⟨fun n => order (x n) .zero (positions (T n)),
    fun n => order_rank (rank n) (Nat.zero_le _) _⟩, fun n eq => ?_, fun P n => ?_⟩
  · simp [eq, positions, order, DayStrategy.zero]
  apply portfolio_ext
  intro p
  simp only [ExprStrategy.toTrader, order_value, amount_positions, DayStrategy.toPortfolio_zero,
    value_zero, add_zero, value_smul]

theorem local_attack (bad : ¬ FiniteUpside (W.atDay i) eval Set.univ) :
    ∃ z : ExprStrategy Φ ℚ, Risk.Backed W eval z ∧ ∀ P : Market Φ ℚ, ∀ B : ℚ,
      ∃ w ∈ W.atDay i, B < worldProfit P eval (z.toTrader P) w i := by
  unfold FiniteUpside at bad
  push Not at bad
  obtain ⟨q, _, b, base, above⟩ := bad
  let T : Trader Φ ℚ := fun j => if i = j then q else 0
  let x (j : ℕ) : ExpressibleFeature Φ ℚ :=
    .safeInv (.sub (Language.quote j (positions q)) (.const b))
  obtain ⟨z, _, rules⟩ := script T x fun j => by
    simp [x, ExpressibleFeature.rank, quote_rank]
  let cost (P : Market Φ ℚ) := max 1 (value (P i) q - b)
  have pos (P) : 0 < cost P := zero_lt_one.trans_le (le_max_left ..)
  have before (P : Market Φ ℚ) (j) (ne : i ≠ j) : z.toTrader P j = 0 := by
    rw [rules, show T j = 0 from ite_eq_right ne, smul_zero]
  have account (P : Market Φ ℚ) (w) (n) (late : i ≤ n) :
      worldProfit P eval (z.toTrader P) w n = (value (eval w) q - value (P i) q) / cost P := by
    unfold worldProfit
    rw [sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le late))]
    · simp only [dayProfit, rules, value_smul, x, ExpressibleFeature.eval,
        ExpressibleFeature.eval_sub, quote_value, amount_positions, T, ite_true, profit_value,
        cost, one_div, inv_mul_eq_div, sub_div]
    intro j _ ne
    rw [dayProfit, before P j (Ne.symm ne), portfolioProfit_zero]
  refine ⟨z, fun P n w hw => ?_, fun P B => ?_⟩
  · rcases lt_or_ge n i with early | late
    · rw [quiet (T := z.toTrader P) (fun j hj => before P j (ne_of_gt hj)) early]
      norm_num
    rw [account P w n late, le_div_iff₀ (pos P)]
    unfold cost
    linarith only [base w (W.anti late hw), le_max_right (1 : ℚ) (value (P i) q - b)]
  obtain ⟨w, hw, big⟩ := above (B * cost P + value (P i) q)
  refine ⟨w, hw, ?_⟩
  rw [account P w i le_rfl, lt_div_iff₀ (pos P)]
  linarith only [big]

theorem unbounded (bad : ¬ ∀ n, FiniteUpside (W.atDay n) eval Set.univ) :
    ∃ z, Risk.Backed W eval z ∧ Forces W eval D z := by
  obtain ⟨i, fail⟩ := not_forall.mp bad
  obtain ⟨z, low, gain⟩ := local_attack fail
  exact ⟨z, low, fun B => ⟨i+1, fun P _ => ⟨i, Nat.lt_succ_self i, gain P B⟩⟩⟩

theorem Individual.finiteUpside (h : Individual W eval D) :
    ∀ n, FiniteUpside (W.atDay n) eval Set.univ := by
  by_contra fail
  obtain ⟨z, low, high⟩ := unbounded (D := D) fail
  exact h.reject low high
end Panel

end Rati.LogicalInduction.Compact
