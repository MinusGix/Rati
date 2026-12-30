/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveRates

/-!
# A reversal at an arbitrarily late date under the actual firm check

Fix one world, one run and one list of policies. No receipt ever arrives.
The first policy tests short versus long. The second buys one short claim
each day. All other policies are idle or compare identical deadlines.

Charge ½ for the short claim exactly once, at a date of our choice after
day zero. The critic makes ¼, the buyer loses ½. Their weights of ½ and ¼
cancel those profits. No account ever needs damping. All checks pass.
Hence a bound on the number of large reversals does not by itself give a
uniform date after which none can occur, even with a fixed enumeration.
-/

namespace Rati.LogicalInduction.SearchDeadline.LateReversal

open Adaptive AdaptiveTests MovingClaims

def W : WorldStream Unit := .const Set.univ
def cost (_ _ : Unit) : Option ℕ := none

def table := Proposer.finiteTable W (paid cost) (dec := fun _ _ => isTrue (Set.mem_univ _))

def select (j : ℕ) : Selector Unit := fun _ _ =>
  if j = 0 then ⟨(), 1, 1⟩ else ⟨(), 2, 0⟩

def base (j : ℕ) : Policy (Claim Unit) where
  day _ _ := Test.holding (if j = 0 then [(((),1), 1)] else [])
  causal n _ := (Test.holding_rank _).le.trans (Nat.zero_le n)

def policies := bank base (fun j => audit (select j))

def prices (d : ℕ) : Market (Claim Unit) ℚ := fun n q =>
  if n = d+1 ∧ q.2 = 1 then 1/2 else 0

theorem unit (d n : ℕ) (q : Claim Unit) : 0 ≤ prices d n q ∧ prices d n q ≤ 1 := by
  unfold prices
  split <;> norm_num

theorem reversal (d : ℕ) : violation (select 0) (prices d) (d+1) = 1/2 := by
  norm_num [violation, select, Comparison.reversal, Comparison.early, Comparison.late, prices]

def reward (k : ℕ) : ℚ := if k = 0 then 1/4 else if k = 1 then -1/2 else 0

theorem daily (d k n : ℕ) (w : Unit) :
    dayProfit (prices d) (paid cost) ((policies k).toTrader (prices d)) w n =
      if n = d+1 then reward k else 0 := by
  unfold policies bank
  split
  · change dayProfit _ _ ((Test.strategy (selected (audit (select (k/2))) (prices d))).toTrader
      (prices d)) w n = _
    rw [Test.profit]
    simp only [selected, audit, Test.excess, Comparison.test]
    by_cases hz : k = 0
    · subst k
      by_cases hn : n = d+1 <;>
        norm_num [select, Test.quote, prices, hn, cost, paid, reward, Comparison.early,
          Comparison.late]
    · have h : k/2 ≠ 0 := by omega
      have ne : k ≠ 1 := by omega
      simp [select, h, Test.quote, Comparison.early, Comparison.late, reward, hz, ne]
  · unfold dayProfit
    change portfolioProfit _ _ ((Test.holding (if k/2 = 0 then [(((),1), 1)] else [])).toPortfolio
      (prices d)) w n = _
    rw [Test.holding_profit]
    by_cases ho : k = 1
    · subst k
      by_cases hn : n = d+1 <;> norm_num [prices, reward, hn, paid, cost]
    · have h : k/2 ≠ 0 := by omega
      have ne : k ≠ 0 := by omega
      simp [h, reward, ho, ne]

theorem solvent (d k m : ℕ) (w : Unit) :
    -1 < worldProfit (prices d) (paid cost)
      (shiftTrader k ((policies k).toTrader (prices d))) w m := by
  unfold worldProfit
  refine lt_of_lt_of_le (b := ∑ n ∈ Finset.range (m+1),
    if n = d+1 then (-1/2 : ℚ) else 0) ?_ (Finset.sum_le_sum ?_)
  · rw [Finset.sum_ite_eq']
    split <;> norm_num
  · intro n _
    by_cases active : k ≤ n
    · rw [show dayProfit (prices d) (paid cost)
          (shiftTrader k ((policies k).toTrader (prices d))) w n =
          dayProfit (prices d) (paid cost) ((policies k).toTrader (prices d)) w n by
            simp [dayProfit, shiftTrader, active], daily]
      unfold reward
      split_ifs <;> norm_num
    · simp only [dayProfit, shiftTrader, active, ↓reduceIte, portfolioProfit_zero]
      split <;> norm_num

theorem passes (d n : ℕ) :
    Proposer.passes table (freeze policies (prices d)) (prices d) n (prices d n) = true := by
  rw [passes_iff_full table policies _ _ n (fun _ _ => rfl)
      (fun k _ m _ w _ => solvent d k m w)]
  intro w _
  simp only [daily]
  by_cases hn : n = d+1
  · subst n
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    norm_num [reward]
  · simp only [hn, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    positivity

theorem checked (d N : ℕ) : CheckedThrough table policies (prices d) N :=
  ⟨fun _ _ _ => by simp [paid, cost], fun n _ => unit d n,
    fun n _ => ⟨prices d, fun _ _ => rfl, passes d n⟩⟩

theorem protected_run (d : ℕ) :
    Protected base (fun j => audit (select j)) W (paid cost) (prices d) :=
  li_of_passes table (fun _ _ _ => by simp [paid, cost]) policies (prices d) (unit d)
    (fun _ => prices d) (fun _ _ _ => rfl) (passes d)

/-- All streams in the witness family pass the same checker forever.
The date can depend on the stream, even when the tolerance is fixed. -/
theorem no_uniform_deadline :
    ¬ ∃ D : ℕ, ∀ P : Market (Claim Unit) ℚ, (∀ N, CheckedThrough table policies P N) →
      ∀ n ≥ D, violation (select 0) P n < 1/2 := by
  rintro ⟨D, bound⟩
  exact (bound (prices D) (checked D) (D+1) (Nat.le_succ _)).ne (reversal D)

end Rati.LogicalInduction.SearchDeadline.LateReversal
