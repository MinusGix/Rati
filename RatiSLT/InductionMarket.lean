/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastCalendar
import Mathlib.Analysis.PSeries

/-!
# Settlement, exposure and a series test

A sequence of shares settles in favor of the buyer. At the time of
each trade both outcomes are still possible. The ask is one minus an
uncertainty cost. We study wagers on the share settling next. Real
quantities give the upper bounds. The witnessing orders are rational
and can be generated without evaluating the cost.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Rati.LogicalInduction Forecast Filter Finset

abbrev Pay := ℕ → ℝ

def truth : Forecast.Path := fun _ => true

def worlds := live truth

def reward (w : Forecast.Path) (n : ℕ) : ℝ := if w n then 1 else 0

def prices (d : Pay) : Market ℕ ℝ := fun n i => if i < n then 1 else 1 - d i

def orders (q : Pay) : Trader ℕ ℝ := fun n => Finsupp.single n (q n)

def profit (d q : Pay) (n : ℕ) : ℝ := ∑ i ∈ range n, q i * d i

def Funded (d q : Pay) := BoundedBelowStream worlds reward (prices d) (orders q)

def Exploit (d q : Pay) := ExploitsStream worlds reward (prices d) (orders q)

/-- The gain is counted only after the evidence has arrived. -/
def Settled (d q : Pay) := Funded d q ∧ ∀ M : ℝ, ∃ n, M < profit d q n

/-- A polynomial time witness may see the prefix. It prints a rational
order and never needs an oracle for the real posterior. -/
def Efficient (q : Pay) : Prop := ∃ f : Rule, BitCost.Fast f ∧
  ∀ n, q n = (f (past truth n) : ℝ)

theorem efficient_orders {q : Pay} (h : Efficient q) :
    ∃ F : Desk, BitCost.Fast F ∧ ∀ n, ∃ a : ℚ, F (past truth n) = [(n, a)] ∧ q n = (a : ℝ) := by
  obtain ⟨f, hf, hq⟩ := h
  exact ⟨_, fast_place hf, fun n => ⟨f (past truth n), by simp [place], hq n⟩⟩

theorem profit_succ (d q : Pay) (n : ℕ) :
    profit d q (n+1) = profit d q n + q n * d n := sum_range_succ ..

theorem mark (d q : Pay) {w : Forecast.Path} {n : ℕ} (hw : w ∈ worlds.atDay n) :
    worldProfit (prices d) reward (orders q) w n =
      profit d q (n+1) - if w n then 0 else q n := by
  have old : (∑ i ∈ range n, dayProfit (prices d) reward (orders q) w i) = profit d q n := by
    refine sum_congr rfl fun i hi => ?_
    simp [dayProfit, orders, reward, hw i (mem_range.mp hi), truth, prices]
  rw [worldProfit, sum_range_succ, old, profit_succ]
  cases e : w n <;> simp [dayProfit, orders, reward, prices, e]
  ring

theorem both (d q : Pay) (r : ℝ → Prop) :
    (∀ n, ∀ w ∈ worlds.atDay n, r (worldProfit (prices d) reward (orders q) w n)) ↔
      ∀ n, r (profit d q (n+1)) ∧ r (profit d q (n+1) - q n) := by
  constructor
  · intro h n
    obtain ⟨w, hw, ew⟩ := possible truth n true
    obtain ⟨v, hv, ev⟩ := possible truth n false
    exact ⟨by simpa [mark d q hw, ew] using h n w hw,
      by simpa [mark d q hv, ev] using h n v hv⟩
  · intro h n w hw
    rw [mark _ _ hw]
    cases w n <;> simp [(h n).1, (h n).2]

variable {d q : Pay}

theorem funded_iff : Funded d q ↔ ∃ B : ℝ, ∀ n, -B ≤ profit d q (n+1) ∧
    -B ≤ profit d q (n+1) - q n :=
  exists_congr fun B => both d q (fun v => -B ≤ v)

theorem Settled.exploit (h : Settled d q) : Exploit d q := by
  refine ⟨h.1, fun M => ?_⟩
  obtain ⟨n, hn⟩ := h.2 (max M 0)
  rcases n with _|n
  · simp [profit] at hn
  · have hw : truth ∈ worlds.atDay n := fun _ _ => rfl
    refine ⟨n, truth, hw, ?_⟩
    rw [mark d q hw]
    simpa [truth] using lt_of_le_of_lt (le_max_left ..) hn

theorem buy_funded (hd : ∀ n, 0 ≤ d n) : Funded d (fun _ => 1) := by
  apply funded_iff.mpr
  refine ⟨1, fun n => ?_⟩
  have a : 0 ≤ profit d (fun _ => 1) (n+1) :=
    sum_nonneg fun i _ => mul_nonneg zero_le_one (hd i)
  constructor <;> linarith

theorem buy_settled (hd : ∀ n, 0 ≤ d n) (hs : ¬ Summable d) :
    Settled d (fun _ => 1) := by
  refine ⟨buy_funded hd, fun M => ?_⟩
  obtain ⟨n, hn⟩ := (((not_summable_iff_tendsto_nat_atTop_of_nonneg hd).mp hs).eventually
    (eventually_gt_atTop M)).exists
  exact ⟨n, by simpa [profit] using hn⟩

theorem efficient_buy : Efficient (fun _ => 1) :=
  ⟨_, BitCost.Fast.const 1, fun _ => by simp⟩

end Rati.SLT.Disclosure
