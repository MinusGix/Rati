/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRisk
import Rati.LogicalInduction.Complete

/-!
# Pooling delayed attacks

Each strategy starts on or after its own index. On any trading day
only finitely many strategies can have started, so the combined orders
are a finite expression. A geometric allocation reserves one unit in
total. The resulting wealth dominates the funded wealth of each
individual strategy multiplied by its allocation.
-/

namespace Rati.LogicalInduction.Compact.Risk

open Finset Universal.Effective

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {n N : ℕ}

namespace Pool

def weight (m : ℕ) : ℚ := Moving.Gate.mesh m / 2

theorem positive (m : ℕ) : 0 < weight m := half_pos (Moving.Gate.mesh_pos m)

theorem total (N : ℕ) : ∑ m ∈ range N, weight m ≤ 1 := by
  unfold weight
  rw [← sum_div]
  linarith only [Moving.Gate.mesh_sum N, Moving.Gate.mesh_pos N]

variable (q : ℕ → ExprStrategy Φ ℚ)

private def part : ℕ → ExprStrategy Φ ℚ
  | 0 => .zero
  | k + 1 => (part k).add ((q k).constScale (weight k))

/-- Day n uses only strategies 0 through n. -/
def mix : ExprStrategy Φ ℚ where
  day n := (part q (n + 1)).day n
  causal n := (part q (n + 1)).causal n

private theorem daily (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (n N : ℕ) :
    dayProfit P eval ((part q N).toTrader P) w n =
      ∑ i ∈ range N, weight i * dayProfit P eval ((q i).toTrader P) w n := by
  induction N with
  | zero =>
    simp [dayProfit, part, ExprStrategy.zero, ExprStrategy.toTrader, DayStrategy.toPortfolio_zero]
  | succ N ih =>
    rw [sum_range_succ, ← ih, part]
    simp only [dayProfit, ExprStrategy.toTrader_add, ExprStrategy.toTrader_constScale,
      portfolioProfit_add, portfolioProfit_smul]

variable {q}

private theorem same (quiet : ∀ i n, n < i → ((q i).day n).orders = [])
    (P : Market Φ ℚ) (lt : n < N) :
    (mix q).toTrader P n = (part q N).toTrader P n := by
  induction N, lt using Nat.le_induction with
  | base => rfl
  | succ k le ih =>
    rw [part, ExprStrategy.toTrader_add, ExprStrategy.toTrader_constScale, ← ih]
    have idle : (q k).toTrader P n = 0 := by
      simp [ExprStrategy.toTrader, DayStrategy.toPortfolio, quiet k n le]
    rw [idle, smul_zero, add_zero]

/-- The same accounting identity works with any sufficiently large
finite cutoff, including one beyond a specific account of interest. -/
theorem profit (quiet : ∀ i n, n < i → ((q i).day n).orders = [])
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (lt : n < N) :
    worldProfit P eval ((mix q).toTrader P) w n =
      ∑ i ∈ range N, weight i * worldProfit P eval ((q i).toTrader P) w n := by
  unfold worldProfit
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← daily, dayProfit, dayProfit,
    same quiet P ((Nat.le_of_lt_succ (mem_range.mp hj)).trans_lt lt)]

theorem dominates (backed : ∀ i, Backed W eval (q i))
    (quiet : ∀ i n, n < i → ((q i).day n).orders = [])
    (P : Market Φ ℚ) (n : ℕ) (w : World) (live : w ∈ W.atDay n) (i : ℕ) :
    weight i * (1 + worldProfit P eval ((q i).toTrader P) w n) ≤
      1 + worldProfit P eval ((mix q).toTrader P) w n := by
  let k := max n i + 1
  have inRange : i ∈ range k := mem_range.mpr (Nat.lt_succ_of_le (le_max_right ..))
  have nn (j : ℕ) (_ : j ∈ range k) :
      0 ≤ weight j * (1 + worldProfit P eval ((q j).toTrader P) w n) :=
    mul_nonneg (positive _).le (by linarith only [backed j P n w live])
  refine le_trans (single_le_sum nn inRange) ?_
  rw [profit quiet P eval w (show n < k from Nat.lt_succ_of_le (le_max_left ..))]
  simp only [mul_add, mul_one, sum_add_distrib]
  exact add_le_add (total k) le_rfl

theorem backed (low : ∀ i, Backed W eval (q i))
    (quiet : ∀ i n, n < i → ((q i).day n).orders = []) :
    Backed W eval (mix q) := by
  intro P n w live
  have nn := mul_nonneg (positive 0).le
    (show 0 ≤ 1 + worldProfit P eval ((q 0).toTrader P) w n by
      linarith only [low 0 P n w live])
  linarith only [nn.trans (dominates low quiet P n w live 0)]

end Pool

/-- Turn uniformly timed single-target attacks into one backed
expression strategy with a uniform deadline for every target. -/
theorem pool_for {test : Market Φ ℚ → Prop}
    (wins : ∀ m : ℕ, ∀ B : ℚ, 0 < B → ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧
      (∀ n < m, (q.day n).orders = []) ∧ ∃ N : ℕ, ∀ P : Market Φ ℚ, test P →
        ∃ n < N, ∃ w ∈ W.atDay n, B < worldProfit P eval (q.toTrader P) w n) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧
      ∀ B : ℚ, ∃ N : ℕ, ∀ P : Market Φ ℚ, test P →
        ∃ n < N, ∃ w ∈ W.atDay n, B < worldProfit P eval (q.toTrader P) w n := by
  let target (m : ℕ) := ((m : ℚ) + 1) / Pool.weight m
  have pos (m) : 0 < target m := div_pos (by positivity) (Pool.positive m)
  choose q low quiet win using fun m => wins m (target m) (pos m)
  refine ⟨Pool.mix q, Pool.backed low quiet, fun B => ?_⟩
  obtain ⟨m, large⟩ := exists_nat_gt B
  obtain ⟨N, force⟩ := win m
  refine ⟨N, fun P fits => ?_⟩
  obtain ⟨n, lt, w, live, high⟩ := force P fits
  refine ⟨n, lt, w, live, ?_⟩
  have share := (div_lt_iff₀' (Pool.positive m)).mp high
  linarith only [large, share, Pool.positive m, Pool.dominates low quiet P n w live m]

theorem pool_of_delayed
    (wins : ∀ m : ℕ, ∀ B : ℚ, 0 < B → ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧
      (∀ n < m, (q.day n).orders = []) ∧ ∃ N : ℕ, ∀ P : Market Φ ℚ, Fits D P →
        ∃ n < N, ∃ w ∈ W.atDay n, B < worldProfit P eval (q.toTrader P) w n) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ Forces W eval D q :=
  pool_for (test := Fits D) wins

theorem pool (_h : Model W eval)
    (wins : ∀ m : ℕ, ∀ B : ℚ, 0 < B → ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧
      (∀ n < m, (q.day n).orders = []) ∧ ∃ N : ℕ, ∀ P : Market Φ ℚ, Fits D P →
        ∃ n < N, ∃ w ∈ W.atDay n, B < worldProfit P eval (q.toTrader P) w n) :
    ∃ q : ExprStrategy Φ ℚ, Backed W eval q ∧ Forces W eval D q :=
  pool_of_delayed wins

end Rati.LogicalInduction.Compact.Risk
