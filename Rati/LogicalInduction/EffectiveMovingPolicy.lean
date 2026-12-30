/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMovingStake
import Rati.LogicalInduction.EffectiveMovingTransfer

/-!
# Compiling causal stake reductions

For each policy we build one new policy before the price path is chosen.
The new policy recovers the mark history in the proposed market using
only earlier rows, and scales the current orders by a rational constant.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Adaptive Reader Finset Worldless

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {X Y Z : Market Φ ℚ} {T : Trader Φ ℚ} {f a d : ℕ → ℚ} {B : ℚ}

variable {U V : Market Φ ℚ → Market Φ ℚ}

/-- The whole current row is available to the transformation. -/
def Causal (U : Market Φ ℚ → Market Φ ℚ) : Prop :=
  ∀ P Q n, (∀ i ≤ n, P i = Q i) → U P n = U Q n

private def fill {n : ℕ} (h : Fin n → Φ → ℚ) : Market Φ ℚ :=
  fun t => if ht : t < n then h ⟨t, ht⟩ else 0

/-- No current price is used to decide the reduction factor. -/
noncomputable def reduce (eval : World → Φ → ℚ) (U : Market Φ ℚ → Market Φ ℚ)
    (F : (ℕ → World → ℚ) → ℕ → ℚ) (p : Policy Φ) : Policy Φ where
  day n h :=
    let r := F (marks (U (fill h)) eval (p.toTrader (fill h))) n
    (p.day n h).constScale r
  causal n h := DayStrategy.rank_scale_le _ _ (Nat.zero_le n) (p.causal n h)

private theorem marks_agree (eval : World → Φ → ℚ) (causal : Causal U)
    (p : Policy Φ) {P Q : Market Φ ℚ} {n : ℕ} (agree : ∀ i ≤ n, P i = Q i) :
    marks (U P) eval (p.toTrader P) n = marks (U Q) eval (p.toTrader Q) n := by
  funext w
  unfold marks worldProfit
  apply sum_congr rfl
  intro t ht
  have le := Nat.le_of_lt_succ (mem_range.mp ht)
  have past := fun i (hi : i ≤ t) => agree i (hi.trans le)
  rw [dayProfit, dayProfit, p.isCausal P Q t past, profit_value, profit_value, causal P Q t past]

theorem reduce_eq (eval : World → Φ → ℚ) (causal : Causal U)
    {F : (ℕ → World → ℚ) → ℕ → ℚ}
    (past : ∀ x y n, (∀ i < n, x i = y i) → F x n = F y n)
    (p : Policy Φ) (P : Market Φ ℚ) :
    (reduce eval U F p).toTrader P =
      weighted (F (marks (U P) eval (p.toTrader P))) (p.toTrader P) := by
  funext n
  let Q := fill (fun i : Fin n => P i.val)
  have eq : F (marks (U Q) eval (p.toTrader Q)) n =
      F (marks (U P) eval (p.toTrader P)) n := by
    apply past
    intro i hi
    apply marks_agree eval causal p
    exact fun j hj => dite_eq_left (hj.trans_lt hi)
  change ((p.day n (fun i => P i.val)).constScale (F (marks (U Q) eval
    (p.toTrader Q)) n)).toPortfolio P = _
  rw [DayStrategy.constScale, DayStrategy.toPortfolio_scale, eq]
  rfl

/-- Uniform in the base market. The reduced policy trades at the
original prices and uses the history of the transformed marks. -/
theorem policy_transfer
    (bounded : ∀ j, ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b)
    (causal : Causal U) (cost : FiniteCost a) (half : ∀ n, a n ≤ 1 / 2)
    (mix : ∀ P n j, U P n j = a n * Z n j + (1 - a n) * V P n j)
    (ref : ∀ n, Respects (W.atDay n) eval (Z n)) (p : Policy Φ) :
    ∃ q : Policy Φ, ∀ P, ExploitsStream W eval (U P) (p.toTrader P) →
      ExploitsStream W eval (V P) (q.toTrader P) := by
  obtain ⟨F, past, works⟩ := stake_exists W cost
  refine ⟨reduce eval U F p, fun P exploit => ?_⟩
  rw [reduce_eq eval causal past]
  obtain ⟨unit, down, ⟨d, total, control⟩, peaks⟩ :=
    works _ (marks_bounded bounded (U P) (p.toTrader P))
  exact weighted_exploits exploit cost half (mix P) ref
    (fun n => ⟨(unit n).1.le, (unit n).2⟩) down total control (peaks exploit.2)

end Rati.LogicalInduction.Universal.Effective.Moving
