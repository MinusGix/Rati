/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskRouting
import Rati.LogicalInduction.CompactRiskComparison

/-!
# How much agreement does a finite prefix need?

At the selected precision the price discrepancy multiplied by the
size of the orders is at most a geometric error. Through any one
horizon only finitely many traded cells have to be approximated.
Other prices may still occur inside the order expressions, which
are always evaluated on the published market.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

open AdaptiveGraded GradedClaims
open Load (Schedule)
open Uniform (Recode Described Supplies)

variable {a : ℕ → ℚ} {C V : Type*} {i k : ℕ}
  {X Y : Market (ℕ × Φ) ℚ} {e : (C → V) → ℕ → Policy Φ}

namespace Routing

open Adaptive (freeze)
variable (p : ℕ → Policy Φ) (Q Z : Market (ℕ × Φ) ℚ)

private theorem deviation {P R Y : Market Φ ℚ} (prices : Reader.UnitPrices Y)
    (d : DayStrategy Φ ℚ) {δ : ℚ} (eval : World → Φ → ℚ) (w : World)
    (near : ∀ z ∈ d.orders, |P n z.1 - R n z.1| ≤ δ) :
    |portfolioProfit P eval (d.toPortfolio Y) w n -
      portfolioProfit R eval (d.toPortfolio Y) w n| ≤ d.l1Bound * δ := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [DayStrategy.toPortfolio, DayStrategy.l1Bound]
  | cons a l ih =>
    have one := near a List.mem_cons_self
    have next := ih (fun z mem => near z (List.mem_cons_of_mem _ mem))
    simp only [DayStrategy.toPortfolio, DayStrategy.l1Bound, List.foldr_cons,
      portfolioProfit_add, portfolioProfit_single] at next ⊢
    rw [add_sub_add_comm, ← mul_sub, sub_sub_sub_cancel_left, add_mul]
    apply (abs_add_le ..).trans
    refine add_le_add ?_ next
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul (a.2.abs_eval_le_bound prices) one (abs_nonneg _) a.2.bound_nonneg

/-- A price comparison only needs the claims in today's orders. -/
theorem price_test (i n : ℕ) (eval : World → Φ → ℚ) (prices : Reader.UnitPrices Q) :
    ∃ F : Finset (ℕ × ℕ × Φ), ∀ R : Market (ℕ × Φ) ℚ,
      (∀ ni ∈ F, |R ni.1 ni.2 - Z ni.1 ni.2| ≤ 1 / ((ni.2.1 : ℚ) + 1)) →
      ∀ w, |dayProfit R (copy eval) ((route p i).toTrader Q) w n -
        dayProfit Z (copy eval) ((route p i).toTrader Q) w n| ≤ (1 / 2 : ℚ)^n := by
  classical
  let Y := readout p Q
  let d := (Adaptive.freeze p Y i).day n
  let k := slot p Y n
  let cell (z : Φ × ExpressibleFeature Φ ℚ) := (n, k, z.1)
  refine ⟨d.orders.toFinset.image cell, fun R near w => ?_⟩
  rw [replay, replay, dayProfit, dayProfit, shiftTrader]
  split
  next le =>
    have low (z) (hz : z ∈ d.orders) := near (cell z)
      (mem_image_of_mem cell (List.mem_toFinset.mpr hz))
    have cap := deviation (P := extract p Q R) (R := extract p Q Z)
      (n := n) (δ := 1 / ((k : ℚ) + 1)) (readout_unit p Q prices) d eval w low
    have bound : d.l1Bound * (1 / ((k : ℚ) + 1)) ≤ (1 / 2 : ℚ) ^ (n+1) := by
      rw [← Nat.cast_succ]
      exact resolution (Adaptive.freeze p Y) le
    exact cap.trans (bound.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_succ _)))
  simp

end Routing

theorem Table.tracks (T : Table W eval D c a) (h : Cube W eval) (le : c ≤ 1)
    (prices : Reader.UnitPrices X) (p : ℕ → Policy Φ) (i : ℕ) :
    Tracks W (copy eval) a X (T.compiler.market X)
      ((route p i).toTrader (T.compiler.market X)) := by
  classical
  intro N
  choose F test using fun n => Routing.price_test p (T.compiler.market X) X i n
    eval (T.unit h le prices)
  obtain ⟨z, paid, near⟩ := T.compare h le prices ((range (N+1)).biUnion F)
  exact ⟨z, paid, fun n hn => test n _ fun cell mem => near cell
    (mem_biUnion.mpr ⟨n, mem_range.mpr (Nat.lt_succ_of_le hn), mem⟩)⟩

end Risk

end Rati.LogicalInduction.Compact
