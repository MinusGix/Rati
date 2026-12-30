/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonalBuild

/-!
# One market across all fixed personal horizons

There is no common bound on the number of days each person may
trade ahead. Each member of the two countable families specifies its
own bound and can use an arbitrary history-dependent finite menu
selected by the exact price on its side.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset
open Horizon (scale scale_pos scale_le)

variable {i n : ℕ} {a b d : ℚ}
variable {P Q : Prices} {T : Trader Claim ℚ}

variable (s : Bool) (m : Team i)

theorem final_start (quiet : ∃ t ≥ i, ∀ n ≥ t, ¬ (account s m P n).Reset i (gap P n)) :
    ∃ t ≥ i, ∀ n ≥ t, since s m P n = t ∧ ¬ (account s m P n).Reset i (gap P n) := by
  classical
  let t := Nat.find quiet
  obtain ⟨le, last⟩ := Nat.find_spec quiet
  change i ≤ t at le
  have first : since s m P t = t := by
    rcases le.eq_or_lt with same | lt
    · exact (since_start s m P same.ge).trans same
    cases eq : t with
    | zero => omega
    | succ k =>
      rw [eq] at lt
      have ik : i ≤ k := Nat.le_of_lt_succ lt
      apply since_reset _ _ ik
      by_contra off
      have earlier : t ≤ k := Nat.find_min' quiet ⟨ik, fun j hj => by
        rcases hj.eq_or_lt with rfl | after
        · exact off
        exact last j (show t ≤ j by omega)⟩
      omega
  refine ⟨t, le, fun n late => ⟨?_, last _ late⟩⟩
  induction n, late using Nat.le_induction with
  | base => exact first
  | succ j hj ih => exact (since_hold _ _ (last j hj)).trans ih

theorem safe (prices : UnitPrices P)
    (quiet : ∃ t ≥ i, ∀ n ≥ t, ¬ (account s m P n).Reset i (gap P n))
    (floor : ∀ n ≥ i, ¬ (account s m P n).Reset i (gap P n) →
      -(30272 / weight i) ≤ (account s m P n).close) :
    IsLogicalInductorStream stream payout (Set.range fun k => (m k).run s P) P := by
  obtain ⟨t, le, final⟩ := final_start s m quiet
  let D := Calendar.Menu.desk s (restart m t)
  have ok := D.funded P prices
  let B := 30272 / weight i
  have pos : 0 < B := div_pos (by norm_num) (weight_pos i)
  refine restart_safe m s t prices ⟨9 + (B + 12) / scale i, fun n w live => ?_⟩
  rcases lt_or_ge n t with early | late
  · have zero : worldProfit P payout (D.trade P) w n = 0 := by
      unfold worldProfit
      exact sum_eq_zero fun j hj => by
        have off : D.trade P j = 0 := restart_zero m s P
          ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt early)
        simp [dayProfit, off, profit_value]
    rw [zero]
    have := scale_pos i
    positivity
  obtain ⟨same, stay⟩ := final n late
  have exposure := floor n (le.trans late) stay
  have budget : (account s m P n).after.mean < 1 := lt_of_not_ge (not_or.mp stay).2
  rw [account, same] at budget exposure
  change (start P (D.trade P) (n + 1)).mean < 1 at budget
  have funds := ok.start_ok (n + 1)
  have ready : (start P (D.trade P) (n + 1)).ready := by
    unfold Balance.mean at budget
    exact ⟨funds, by linarith only [budget, funds.2], by linarith only [budget, funds.1]⟩
  exact Horizon.upper_of (H := i) (B := B) ok ready exposure w live

theorem safe_column (s : Bool) (l : Family) (i : ℕ) (prices : UnitPrices P)
    {u v : ℕ → ℚ} (eq : ∀ n, gap P n = u n + v n)
    (quiet : ∃ t ≥ i, ∀ n ≥ t, ¬ (column s l P n i).Reset i (u n + v n))
    (bound : ∀ n ≥ i, ¬ (column s l P n i).Reset i (u n + v n) →
      -(30272 / weight i) ≤ (column s l P n i).close) :
    IsLogicalInductorStream stream payout (Set.range fun k => (l i k).run s P) P := by
  refine safe s (l i) prices ?_ ?_
  · simpa only [column, ← eq] using quiet
  simpa only [column, ← eq] using bound

theorem teams (l r : Family) :
    ∃ P : Prices, UnitPrices P ∧ ∀ i,
      IsLogicalInductorStream stream payout (Set.range fun k => (l i k).run false P) P ∧
      IsLogicalInductorStream stream payout (Set.range fun k => (r i k).run true P) P := by
  obtain ⟨P, u, v, prices, eq, run⟩ := build l r
  refine ⟨P, prices, fun i => ?_⟩
  obtain ⟨t, le, last⟩ := run.uninterrupted i
  refine ⟨safe_column false l i prices eq ⟨t, le, fun n hn => (last n hn).1⟩ ?_,
    safe_column true r i prices eq ⟨t, le, fun n hn => (last n hn).2⟩ ?_⟩
  · intro n hin
    have h := run.closed n
    exact individual h.validL h.boxL h.boxR h.floorL hin
  intro n hin
  have h := run.closed n
  exact individual h.validR h.boxL h.boxR h.floorR hin

/-- Protection with no common bound on the readers' finite horizons. -/
theorem protects {L R : Set Menu} (left : L.Countable) (right : R.Countable) :
    ∃ P : Prices, UnitPrices P ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run true P) '' R) P :=
  of_teams teams left right

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
