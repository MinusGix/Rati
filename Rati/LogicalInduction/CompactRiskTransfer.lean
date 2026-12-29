/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRisk
import Rati.LogicalInduction.CompactUniformTransfer

/-!
# Transferring an exploit using different witnesses for finite prefixes

For each horizon, one schedule of dated worlds relates the actual
prices to an auxiliary market. Undo the mixture algebraically. Only
the profit of the policy on that horizon has to approximate its
profit at the base prices. The stake reduction is independent of
both the horizon and the mixture.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open Moving (marks stake_exists weighted previous)
open Load (Schedule)

variable {X Y : Market Φ ℚ} {T : Trader Φ ℚ} {a : ℕ → ℚ}
  {U : Market Φ ℚ → Market Φ ℚ}

def undo (z : Schedule W) (eval : World → Φ → ℚ) (Y : Market Φ ℚ) (n : ℕ) (j : Φ) : ℚ :=
  (1 + (z.book n).mass n) * Y n j - (z.book n).valueAt eval n j

theorem undo_eq (z : Schedule W) (eval : World → Φ → ℚ) (Y : Market Φ ℚ) :
    z.Mixes eval (undo z eval Y) Y :=
  fun _ _ => (sub_add_cancel _ _).symm

def Tracks (W : WorldStream World) (eval : World → Φ → ℚ) (a : ℕ → ℚ)
    (X Y : Market Φ ℚ) (T : Trader Φ ℚ) :=
  ∀ N, ∃ z : Schedule W, (∀ n, z.fee n ≤ a n) ∧
    ∀ n ≤ N, ∀ w, |dayProfit (undo z eval Y) eval T w n -
      dayProfit X eval T w n| ≤ (1 / 2 : ℚ) ^ n

theorem weighted_gap
    (z : Schedule W) (close : ∀ n ≤ m, ∀ w, |dayProfit (undo z eval Y) eval T w n -
      dayProfit X eval T w n| ≤ (1 / 2 : ℚ) ^ n)
    {f : ℕ → ℚ} (small : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (w : World) :
    worldProfit (undo z eval Y) eval (weighted f T) w m -
      worldProfit X eval (weighted f T) w m ≤ ∑ n ∈ range (m+1), (1 / 2 : ℚ)^n := by
  rw [worldProfit, worldProfit, ← sum_sub_distrib]
  apply sum_le_sum
  intro n hn
  have step := (le_abs_self _).trans (close n (Nat.le_of_lt_succ (mem_range.mp hn)) w)
  rw [dayProfit, dayProfit, weighted, portfolioProfit_smul, portfolioProfit_smul, ← mul_sub]
  exact (mul_le_mul_of_nonneg_left step (small n).1).trans
    (mul_le_of_le_one_left (by positivity) (small n).2)

/-- The approximate transfers use just one stake rule and one bound. -/
theorem transfer (cost : FiniteCost a)
    (bounded : ∀ j, ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b)
    (causal : Moving.Causal U) :
    ∃ F : (ℕ → World → ℚ) → ℕ → ℚ,
      (∀ x y n, (∀ i < n, x i = y i) → F x n = F y n) ∧
      ∀ (p : Policy Φ) P, Tracks W eval a P (U P) (p.toTrader P) →
        ExploitsStream W eval (U P) (p.toTrader P) →
        ExploitsStream W eval P ((Moving.reduce eval U F p).toTrader P) := by
  obtain ⟨F, past, works⟩ := stake_exists W cost
  refine ⟨F, past, fun p P tracks exploit => ?_⟩
  rw [Moving.reduce_eq eval causal past]
  let f := F (marks (U P) eval (p.toTrader P))
  obtain ⟨unit, down, ⟨d, total, control⟩, peaks⟩ :=
    works _ (Moving.marks_bounded bounded (U P) (p.toTrader P))
  have small (n) : 0 ≤ f n ∧ f n ≤ 1 := ⟨(unit n).1.le, (unit n).2⟩
  obtain ⟨b, loss⟩ := exploit.1
  have risk (n w) (hw : w ∈ W.atDay n) : -|b| ≤ worldProfit (U P) eval (p.toTrader P) w n :=
    (neg_le_neg (le_abs_self _)).trans (loss n w hw)
  have big := Moving.preserves (abs_nonneg b) risk small down (peaks exploit.2)
  obtain ⟨L, cap⟩ := (((cost.scale (abs_nonneg b)).add total).add Moving.mesh_cost).2
  apply Reader.exploits_of_gap (M := L) big
  intro N w _
  obtain ⟨z, paid, close⟩ := tracks N
  have fee (n v) (hv : v ∈ W.atDay n) :
      z.fee n * f n * (1 + previous (marks (U P) eval (p.toTrader P)) n v) ≤ d n := by
    rcases le_total 0 (1 + previous (marks (U P) eval (p.toTrader P)) n v) with pos | neg
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (paid n) (small n).1) pos).trans (control n v hv)
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (z.budget.1 n) (small n).1) neg).trans
      (total.1 n)
  have diff := Schedule.paid (undo_eq z eval (U P)) risk (abs_nonneg b) small down total fee w N
  have approx := weighted_gap z close small w
  refine le_trans ?_ (cap (N+1))
  rw [sum_add_distrib]
  have le : ∑ t ∈ range (N+1), (|b| * z.fee t + d t) ≤
      ∑ t ∈ range (N+1), (|b| * a t + d t) :=
    sum_le_sum fun t _ => add_le_add_left (mul_le_mul_of_nonneg_left (paid t) (abs_nonneg b)) _
  exact (sub_le_iff_le_add.mpr (by linarith only [diff, approx, le]))

end Risk

end Rati.LogicalInduction.Compact
