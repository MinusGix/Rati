/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveTests

/-!
# A finite list of simultaneous tests as one adaptive trader

Pick the whole list, including its length, from the strictly earlier price
history. Only the continuous stakes read today's prices. No bound on list
length uniform in time is assumed. Trading all tests on every date avoids
requiring an exploit to concentrate on one fixed test index.
-/

namespace Rati.LogicalInduction.AdaptiveBatch

open Adaptive MovingClaims

variable {Φ World : Type*}

def orders (n : ℕ) : List (Test Φ) → DayStrategy Φ ℚ
  | [] => DayStrategy.zero
  | t :: ts => DayStrategy.add ((Test.strategy (fun _ => t)).day n) (orders n ts)

theorem rank (n : ℕ) (ts : List (Test Φ)) : (orders n ts).rank ≤ n := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t _ ih =>
    rw [orders, DayStrategy.rank_add]
    exact max_le ((Test.strategy (fun _ => t)).causal n) ih

abbrev Schedule (Φ : Type*) := (n : ℕ) → (Fin n → Φ → ℚ) → List (Test Φ)

def policy (a : Schedule Φ) : Policy Φ where
  day n h := orders n (a n h)
  causal n _ := rank n _

def chosen (a : Schedule Φ) (P : Market Φ ℚ) (n : ℕ) := a n (fun i => P i.val)

def charge (ts : List (Test Φ)) (v : Φ → ℚ) := (ts.map (fun t => t.loss v)).sum

theorem nonneg (ts : List (Test Φ)) (v : Φ → ℚ) : 0 ≤ charge ts v := by
  induction ts with
  | nil => exact le_rfl
  | cons t ts ih =>
    rw [charge, List.map_cons, List.sum_cons]
    exact add_nonneg (mul_nonneg t.nonneg (sq_nonneg _)) ih

theorem loss_le {ts : List (Test Φ)} {t : Test Φ} (mem : t ∈ ts) (v : Φ → ℚ) :
    t.loss v ≤ charge ts v := by
  induction ts with
  | nil => contradiction
  | cons u ts ih =>
    rw [charge, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · exact le_add_of_nonneg_right (nonneg ts v)
    · exact (ih h).trans (le_add_of_nonneg_left (mul_nonneg u.nonneg (sq_nonneg _)))

theorem charge_le (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World)
    (n : ℕ) (ts : List (Test Φ)) (valid : ∀ t ∈ ts, t.quote (eval w) ≤ t.upper) :
    charge ts (P n) ≤ portfolioProfit P eval ((orders n ts).toPortfolio P) w n := by
  induction ts with
  | nil => simp [charge, orders, DayStrategy.toPortfolio_zero]
  | cons t ts ih =>
    rw [charge, List.map_cons, List.sum_cons, orders, DayStrategy.toPortfolio_add,
      portfolioProfit_add]
    refine add_le_add ?_ (ih fun u m => valid u (by simp [m]))
    have h := Test.loss_le_profit_add (fun _ => t) P eval n w (r := 0)
      (by simpa using valid t (by simp))
    rw [mul_zero, add_zero] at h
    exact h

/-- The guarantee needs only non-exploitation by this one policy. Its
validity hypothesis concerns the tests actually chosen on this path. -/
theorem bounded {W : WorldStream World} {eval : World → Φ → ℚ} {P : Market Φ ℚ}
    (a : Schedule Φ) (live : ∀ n, (W.atDay n).Nonempty)
    (valid : ∀ n, ∀ w ∈ W.atDay n, ∀ t ∈ chosen a P n, t.quote (eval w) ≤ t.upper)
    (safe : ¬ExploitsStream W eval P ((policy a).toTrader P)) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1), charge (chosen a P n) (P n) ≤ C := by
  have cover (N) (w) (hw : w ∈ W.atDay N) :
      (∑ n ∈ Finset.range (N+1), charge (chosen a P n) (P n)) ≤
      worldProfit P eval ((policy a).toTrader P) w N := by
    apply Finset.sum_le_sum
    intro n hn
    exact charge_le P eval w n (chosen a P n)
      (valid n w (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hw))
  by_contra! big
  apply safe
  constructor
  · refine ⟨0, fun N w hw => ?_⟩
    rw [neg_zero]
    exact (Finset.sum_nonneg (fun _ _ => nonneg _ _)).trans (cover N w hw)
  · intro M
    obtain ⟨N, hN⟩ := big M
    obtain ⟨w, hw⟩ := live N
    exact ⟨N, w, hw, hN.trans_le (cover N w hw)⟩

end Rati.LogicalInduction.AdaptiveBatch
