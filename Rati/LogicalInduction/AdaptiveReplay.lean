/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptivePolicy

/-!
# Replay of the budgeted firm

Replace every strategy by one with the same orders up to and including
today. At any candidate price the check gives the same answer. In particular
the switch between branches of one policy leaves all earlier liabilities
on its account. Neither its activation date nor its budget is reset.
-/

namespace Rati.LogicalInduction.Adaptive

open Existence Proposer

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {n : ℕ} {s t : ExprStrategy Φ ℚ} {e f : ℕ → ExprStrategy Φ ℚ}

/-- Equal order lists through a specified date. -/
def SameOrders (s t : ExprStrategy Φ ℚ) (n : ℕ) : Prop :=
  ∀ d ≤ n, s.day d = t.day d

namespace SameOrders

theorem profit (h : SameOrders s t n) (k : ℕ) (hist : Market Φ ℚ) (v : Φ → ℚ)
    {m : ℕ} (hm : m ≤ n) :
    evalWorldProfit s k hist v m = evalWorldProfit t k hist v m := by
  unfold evalWorldProfit
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm)]

theorem remaining (h : SameOrders s t n) (k : ℕ) (b : ℚ) (hist : Market Φ ℚ) (v : Φ → ℚ) :
    remBudget s k b hist n v = remBudget t k b hist n v := by
  cases n with
  | zero => rfl
  | succ m => simp only [remBudget, h.profit k hist v (Nat.le_succ m)]

theorem factor (h : SameOrders s t n) (k : ℕ) (b : ℚ) (hist : Market Φ ℚ) (v V : Φ → ℚ) :
    budgeterFactor s k b hist n v V = budgeterFactor t k b hist n v V := by
  unfold budgeterFactor
  rw [h n le_rfl, h.remaining]

variable [DecidableEq Φ]

theorem support (h : SameOrders s t n) :
    strategySupportUpTo s n = strategySupportUpTo t n := by
  unfold strategySupportUpTo
  exact Finset.biUnion_congr rfl fun i hi => by
    rw [h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem violation (h : SameOrders s t n) (fp : FiniteProjectionStream W eval)
    (k : ℕ) (b : ℚ) (hist : Market Φ ℚ) :
    violatedBefore fp s k b hist n ↔ violatedBefore fp t k b hist n := by
  unfold violatedBefore
  rw [h.support]
  apply exists_congr
  intro m
  apply and_congr_right
  intro hm
  simp only [h.profit k hist _ hm.le]

theorem scale (h : SameOrders s t n) (fp : FiniteProjectionStream W eval)
    (k : ℕ) (b : ℚ) (hist : Market Φ ℚ) (V : Φ → ℚ) :
    budgeterScale fp s k b hist n V = budgeterScale fp t k b hist n V := by
  classical
  have hf : (fun v => budgeterFactor s k b hist n v V) =
      (fun v => budgeterFactor t k b hist n v V) := funext fun v => h.factor k b hist v V
  simp only [budgeterScale, h.violation, h.support, hf]

/-- The executable damping calculation replays at every budget and activation date. -/
theorem damping_eq_of_orders (h : SameOrders s t n) (fp : FiniteProjectionStream W eval)
    (k : ℕ) (b : ℚ) (hist : Market Φ ℚ) (V : Φ → ℚ) :
    damping fp s k b hist n V = damping fp t k b hist n V := by
  rw [damping_eq, damping_eq, h.scale]

theorem portfolio (h : SameOrders s t n) (fp : FiniteProjectionStream W eval)
    (k : ℕ) (b : ℚ) (hist : Market Φ ℚ) (V : Φ → ℚ) :
    budgeterPort fp s k b hist n V = budgeterPort fp t k b hist n V := by
  unfold budgeterPort
  rw [h.scale, h n le_rfl]

end SameOrders

/-- Only the first n+1 indices participate in today's check. -/
def Replay (e f : ℕ → ExprStrategy Φ ℚ) (n : ℕ) : Prop :=
  ∀ k ≤ n, SameOrders (e k) (f k) n

theorem freeze_replay (enum : ℕ → Policy Φ) {P Q : Market Φ ℚ}
    (h : ∀ d < n, P d = Q d) : Replay (freeze enum P) (freeze enum Q) n :=
  fun k _ => freeze_agree enum h k

namespace Replay

theorem cutoff_eq_of_replay (h : Replay e f n) : cutoff e n = cutoff f n := by
  have eq : (∑ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1), ((e k).day i).l1Bound) =
      ∑ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1), ((f k).day i).l1Bound := by
    refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun i hi => ?_
    rw [h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) i
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  simp only [cutoff, eq]

variable [DecidableEq Φ]

theorem active (h : Replay e f n) : tradingFirmClaims e n = tradingFirmClaims f n := by
  unfold tradingFirmClaims
  exact Finset.biUnion_congr rfl fun k hk => by
    rw [h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) n le_rfl]

theorem firm (h : Replay e f n) (fp : FiniteProjectionStream W eval)
    (hist : Market Φ ℚ) (V : Φ → ℚ) :
    tradingFirmDay fp e hist n V = tradingFirmDay fp f hist n V := by
  unfold tradingFirmDay
  rw [← cutoff_eq, ← cutoff_eq, h.cutoff_eq_of_replay]
  refine Finset.sum_congr rfl fun k hk => ?_
  have same := h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  simp only [same.portfolio, same n le_rfl]

/-- The entire executable check, for every proposed price vector. -/
theorem check (h : Replay e f n) (fp : FiniteProjectionStream W eval)
    (hist : Market Φ ℚ) (V : Φ → ℚ) :
    passes fp e hist n V = passes fp f hist n V := by
  apply Bool.eq_iff_iff.mpr
  rw [passes_iff, passes_iff, h.firm]

end Replay

end Rati.LogicalInduction.Adaptive
