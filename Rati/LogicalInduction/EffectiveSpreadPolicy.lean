/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadTransfer
import Rati.LogicalInduction.EffectiveSpreadCompile

/-!
# Reducing the stake using only the observed past

The record depends on the actual decisions and quotes of the published
market. Its value for today's order can be computed from strictly earlier
rows, even with an arbitrary signal. One compiled rule is registered for
each rational choice of starting reserve.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Finset Reader

variable {P Q : Market Φ ℚ}

theorem causal (s : ℕ → ℚ → σ) (pin : ℕ → Bool) (claim : ℕ → Φ) (r : Rule σ Φ) :
    IsCausal (execute s pin claim r) := by
  intro X Y n agree
  rw [execute, execute, agree n le_rfl]
  exact (r _).isCausal X Y n agree

variable (eval : World → Φ → ℚ) (v : World) (B : ℚ)
  (s : ℕ → ℚ → σ) (pin : ℕ → Bool) (claim : ℕ → Φ) (r : Rule σ Φ)

noncomputable def factor (P : Market Φ ℚ) : ℕ → ℚ :=
  let Y := publish pin claim P
  fraction (balance v B eval Y (execute s pin claim r Y))

theorem factor_past (n : ℕ) (eq : ∀ i < n, P i = Q i) :
    factor eval v B s pin claim r P n = factor eval v B s pin claim r Q n := by
  apply fraction_past
  intro i hi
  apply congrArg (center v B)
  funext w
  unfold amounts worldProfit
  apply sum_congr rfl
  intro t ht
  have past (j : ℕ) (le : j ≤ t) : publish pin claim P j = publish pin claim Q j :=
    congrArg (quote pin claim j) (eq j
      ((le.trans (Nat.le_of_lt_succ (mem_range.mp ht))).trans_lt hi))
  rw [dayProfit, dayProfit, causal s pin claim r _ _ t past, profit_value, profit_value,
    past t le_rfl]

private def fill {n : ℕ} (h : Fin n → Φ → ℚ) : Market Φ ℚ :=
  fun t => if ht : t < n then h ⟨t, ht⟩ else 0

noncomputable def policy : σ → Policy Φ :=
  fun b => {
    day n h := ((compile pin claim r b).day n h).constScale
      (factor eval v B s pin claim r (fill h) n)
    causal n h := DayStrategy.rank_scale_le _ _ (Nat.zero_le n)
      ((compile pin claim r b).causal n h) }

theorem policy_eq (P : Market Φ ℚ) :
    Moving.execute (Moving.scale s (fun _ => 1/8)) claim (policy eval v B s pin claim r) P =
      Moving.weighted (factor eval v B s pin claim r P)
        (Moving.execute (Moving.scale s (fun _ => 1/8)) claim (compile pin claim r) P) := by
  funext n
  have eq : factor eval v B s pin claim r (fill fun i : Fin n => P i.val) n =
      factor eval v B s pin claim r P n :=
    factor_past eval v B s pin claim r n (fun _ hi => dite_eq_left hi)
  simp only [Moving.execute, policy, Policy.toTrader, Moving.weighted, eq,
    DayStrategy.constScale, DayStrategy.toPortfolio_scale, ExpressibleFeature.eval]

theorem offset_bounds (unit : UnitPrices P) (n : ℕ) :
    0 ≤ offset pin claim n (P n) ∧ offset pin claim n (P n) ≤ 1/8 := by
  unfold offset
  split <;> constructor <;> linarith only [(unit n (claim n)).1, (unit n (claim n)).2]

theorem publish_unit (unit : UnitPrices P) : UnitPrices (publish pin claim P) := by
  rintro n (_ | j) <;> obtain ⟨nn, le⟩ := offset_bounds pin claim unit n <;>
    simp only [publish, quote]
  · constructor <;> linarith
  constructor <;> linarith only [nn, le, (unit n j).1, (unit n j).2]

theorem offset_finite (cost : FiniteCost (fun n => 1 - P n (claim n))) :
    FiniteCost (fun n => offset pin claim n (P n)) := by
  apply (cost.scale (by norm_num : (0 : ℚ) ≤ 1/8)).of_eventually_le
  · intro n
    unfold offset
    split
    · exact mul_nonneg (by norm_num) (cost.1 n)
    exact le_rfl
  refine ⟨0, fun n _ => ?_⟩
  unfold offset
  split
  · exact le_rfl
  exact mul_nonneg (by norm_num) (cost.1 n)

/-- A successful policy on the published quotes induces a successful
policy on the base prices. The reserve is selected before seeing prices. -/
theorem policy_exploits (live : v ∈ W.limit) (top : ∀ j, eval v j = 1)
    (unit : UnitPrices P) (cost : FiniteCost (fun n => 1 - P n (claim n)))
    (start : 1 ≤ B)
    (risk : Risk W eval (publish pin claim P) (execute s pin claim r (publish pin claim P)) B)
    (high : UnboundedAboveStream (worlds W) (pay eval) (publish pin claim P)
      (execute s pin claim r (publish pin claim P))) :
    ExploitsStream W eval P (Moving.execute (Moving.scale s (fun _ => 1/8)) claim
      (policy eval v B s pin claim r) P) := by
  rw [policy_eq]
  have track : Tracks v eval P (publish pin claim P)
      (execute s pin claim r (publish pin claim P)) (fun n => offset pin claim n (P n))
      (Moving.execute (Moving.scale s (fun _ => 1/8)) claim (compile pin claim r) P) :=
    compile_day top s pin claim r P
  exact track.exploits live (offset_bounds pin claim unit) (offset_finite pin claim cost)
    start risk high

end Rati.LogicalInduction.Universal.Effective.Spread
