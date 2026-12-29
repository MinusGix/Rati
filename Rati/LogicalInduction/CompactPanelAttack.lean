/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelResponse
import Rati.LogicalInduction.CompactPanelCharges

/-!
# A continuous trader whose gain stays above each target

The reference market pays for a fresh unit-spread order every day.
The difference between its marks and the trader's actual marks is
the sum of the daily advantages. Every term is nonnegative on every
price path, and on permitted paths the lower bounds have unbounded
partial sums. The same deadline works for all paths and all worlds.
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

/-- Stronger than an upside witnessed once in one live world. -/
def Wins (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (q : ExprStrategy Φ ℚ) :=
  ∀ B : ℚ, ∃ N, ∀ n ≥ N, ∀ P : Market Φ ℚ, Fits D P →
    ∀ w ∈ W.atDay n, B < worldProfit P eval (q.toTrader P) w n

theorem Wins.forces {q : ExprStrategy Φ ℚ} (live : ∀ n, (W.atDay n).Nonempty)
    (h : Wins W eval D q) : Forces W eval D q := by
  intro B
  obtain ⟨N, earn⟩ := h B
  obtain ⟨w, hw⟩ := live N
  exact ⟨N+1, fun P fit => ⟨N, Nat.lt_succ_self _, w, hw, earn N le_rfl P fit w hw⟩⟩

theorem Charge.orders (h : Charge W eval Q D e) (delay : ∀ i < m, e i = 0) :
    ∃ q : ExprStrategy Φ ℚ, ∀ P : Market Φ ℚ,
      (∀ i < m, q.toTrader P i = 0) ∧ UnitOrders W eval (q.toTrader P) ∧
      (∀ i, 0 ≤ edge (Q i) (P i) (q.toTrader P i)) ∧
      (Fits D P → ∀ i, e i / 2 ≤ edge (Q i) (P i) (q.toTrader P i)) := by
  have one (i) : ∃ d : DayStrategy Φ ℚ, d.rank ≤ i ∧ ∀ P : Market Φ ℚ,
      (i < m → d.toPortfolio P = 0) ∧ Spread (W.atDay i) eval (d.toPortfolio P) 1 ∧
      0 ≤ edge (Q i) (P i) (d.toPortfolio P) ∧
      (P i ∈ D i → e i / 2 ≤ edge (Q i) (P i) (d.toPortfolio P)) := by
    by_cases early : i < m
    · exact ⟨.zero, Nat.zero_le _, fun P => by
        simp [delay i early, edge, Spread, DayStrategy.toPortfolio_zero]⟩
    have bad : e i = 0 ∨ 0 < e i ∧ ¬ Test (W.atDay i) eval (Q i) (D i) (e i) :=
      (h i).imp_right fun high => ⟨high.1, high.2.2⟩
    obtain ⟨d, rank, ok⟩ := respond i bad
    exact ⟨d, rank, fun P => ⟨fun lt => (early lt).elim, ok P⟩⟩
  choose d rank ok using one
  exact ⟨⟨d, rank⟩, fun P => ⟨fun i => (ok i P).1, fun i => (ok i P).2.1,
    fun i => (ok i P).2.2.1, fun fit i => (ok i P).2.2.2 (fit i)⟩⟩

theorem mark (P Q : Market Φ ℚ) (T : Trader Φ ℚ) (eval : World → Φ → ℚ) (w : World) (n) :
    worldProfit P eval T w n =
      worldProfit Q eval T w n + ∑ i ∈ range (n+1), edge (Q i) (P i) (T i) := by
  rw [worldProfit, worldProfit, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [dayProfit, dayProfit, profit_value, profit_value, edge]
  ring

/-- Convert a divergent sum of advantages on unit orders into
a continuous strategy with a one-unit floor. -/
theorem collect {q : ExprStrategy Φ ℚ} {B : ℚ} (pos : 0 < B)
    (low : ∀ T : Trader Φ ℚ, (∀ i < m, T i = 0) → UnitOrders W eval T →
      ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit Q eval T w n)
    (nn : ∀ i, 0 ≤ e i) (unbounded : ¬ FiniteCost e)
    (orders : ∀ P : Market Φ ℚ, (∀ i < m, q.toTrader P i = 0) ∧
      UnitOrders W eval (q.toTrader P) ∧ (∀ i, 0 ≤ edge (Q i) (P i) (q.toTrader P i)) ∧
      (Fits D P → ∀ i, e i / 2 ≤ edge (Q i) (P i) (q.toTrader P i))) :
    ∃ q, Risk.Backed W eval q ∧ Wins W eval D q := by
  have bound (P : Market Φ ℚ) (n) (w) (hw : w ∈ W.atDay n) :
      (-B + ∑ i ∈ range (n+1), edge (Q i) (P i) (q.toTrader P i)) / B ≤
        worldProfit P eval ((q.constScale B⁻¹).toTrader P) w n := by
    have scale : (q.constScale B⁻¹).toTrader P = fun i => B⁻¹ • q.toTrader P i :=
      funext (ExprStrategy.toTrader_constScale _ _ _)
    rw [scale, worldProfit_smul, inv_mul_eq_div, mark P Q]
    exact div_le_div_of_nonneg_right (add_le_add (low _ (orders P).1 (orders P).2.1 n w hw)
      le_rfl) pos.le
  refine ⟨q.constScale B⁻¹, fun P n w hw => le_trans ?_ (bound P n w hw), fun A => ?_⟩
  · rw [le_div_iff₀ pos, neg_one_mul]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => (orders P).2.2.1 i)
  have big : ∃ N, 2 * (A * B + B) < ∑ i ∈ range N, e i := by
    by_contra! cap
    exact unbounded ⟨nn, _, cap⟩
  obtain ⟨N, high⟩ := big
  refine ⟨N, fun n late P fit w hw => lt_of_lt_of_le ?_ (bound P n w hw)⟩
  have large := high.trans_le (sum_le_sum_of_subset_of_nonneg
    (range_mono (late.trans (Nat.le_succ n))) (fun i _ _ => nn i))
  have total := sum_le_sum (s := range (n+1)) fun i _ => (orders P).2.2.2 fit i
  rw [← sum_div] at total
  rw [lt_div_iff₀ pos]
  linarith only [total, large]

theorem attack (fund : DailyFunding W eval Q) (bad : ¬ Budget W eval Q D) :
    ∃ q, Risk.Backed W eval q ∧ Wins W eval D q := by
  by_cases filled : ∀ n, (D n).Nonempty
  case neg =>
    refine ⟨.zero, fun P n w _ => ?_, fun _ => ⟨0, fun n _ P fit =>
      (filled fun k => ⟨P k, fit k⟩).elim⟩⟩
    simp [worldProfit, dayProfit, ExprStrategy.zero, ExprStrategy.toTrader,
      DayStrategy.toPortfolio_zero]
  obtain ⟨m, B, pos, low⟩ := fund
  obtain ⟨e, charge, delay, unbounded⟩ := divergent filled bad m
  obtain ⟨q, orders⟩ := charge.orders delay
  exact collect pos low charge.nonneg unbounded orders

end Panel

end Rati.LogicalInduction.Compact
