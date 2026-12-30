/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelSkew

/-!
# One purchase and many premium sales

The fractions spent on purchases telescope along *every* price path.
Proceeds of a sale are measured relative to a benchmark whose marks
fund all unit orders. The sum of these two accounts gives a uniform
floor and a lower bound on the trader's wealth.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

variable {S : Finset ℕ} {T : Trader Φ ℚ} {g : ℕ → ExpressibleFeature Φ ℚ}
  {B M : ℚ}

namespace Plan

def keep (g : ℕ → ExpressibleFeature Φ ℚ) : ℕ → ExpressibleFeature Φ ℚ
  | 0 => .const 1
  | i+1 => .mul (keep g i) (g i)

def share (g : ℕ → ExpressibleFeature Φ ℚ) (P : Market Φ ℚ) (i : ℕ) :=
  (keep g i).eval P * (1 - (g i).eval P)

noncomputable def sell (T : Trader Φ ℚ) (g : ℕ → ExpressibleFeature Φ ℚ) (P : Market Φ ℚ) :
    Trader Φ ℚ := fun i => (-(g i).eval P) • T i

def receipt (eval : World → Φ → ℚ) (Q : Market Φ ℚ) (T : Trader Φ ℚ)
    (g : ℕ → ExpressibleFeature Φ ℚ) (P : Market Φ ℚ)
    (M B : ℚ) (w : World) (i : ℕ) :=
  share g P i * (1 + M * (value (eval w) (T i) - value (P i) (T i))) +
  (g i).eval P * (value (P i) (T i) - value (Q i) (T i)) / B

variable (h : Plan W eval Q D ε S T g)

include h

theorem keep_rank (i : ℕ) : (keep g i).rank ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (max_le ih (h.legal i)).trans (Nat.le_succ _)

theorem keep_nn (P : Market Φ ℚ) (i : ℕ) : 0 ≤ (keep g i).eval P := by
  induction i with
  | zero => exact zero_le_one
  | succ i ih => exact mul_nonneg ih (h.nn P i)

theorem total (P : Market Φ ℚ) (n : ℕ) : ∑ i ∈ range n, share g P i ≤ 1 := by
  have telescope (k) : ∑ i ∈ range k, share g P i = 1 - (keep g k).eval P := by
    induction k with
    | zero => simp [keep, ExpressibleFeature.eval]
    | succ k ih =>
      rw [sum_range_succ, ih]
      simp only [share, keep, ExpressibleFeature.eval]
      ring
  rw [telescope]
  exact sub_le_self _ (h.keep_nn P n)

theorem sell_unit (P : Market Φ ℚ) : UnitOrders W eval (sell T g P) := by
  intro i w hw v hv
  have clipped := (h.unit i).neg.smul _ (h.nn P i) w hw v hv
  simpa [sell, smul_neg, neg_smul] using clipped.trans (show (g i).eval P * 1 ≤ 1 by
    simpa using h.le P i)

theorem receipt_nn (pos : 0 < ε) (bp : 0 < B) (mp : 0 < M) (eq : M * (3 * ε) = 1)
    (P : Market Φ ℚ) {w} (live : w ∈ W.atDay n) (i) (hi : i ≤ n) :
    0 ≤ receipt eval Q T g P M B w i := by
  apply add_nonneg
  · rcases (h.le P i).eq_or_lt with full | partialBuy
    · simp [share, full]
    have paid := (h.buy P i partialBuy).1 w (W.anti hi live)
    exact mul_nonneg (mul_nonneg (h.keep_nn P i) (sub_nonneg.mpr (h.le P i)))
      (by linarith only [eq, mul_le_mul_of_nonneg_left paid mp.le])
  by_cases hit : i ∈ S
  · rcases (h.nn P i).eq_or_lt with zero | premium
    · simp [← zero]
    exact div_nonneg (mul_nonneg premium.le (pos.trans (h.sale P i hit premium)).le) bp.le
  simp [(h.idle i hit).1]

theorem orders (M B : ℚ) :
    ∃ z : ExprStrategy Φ ℚ, (∀ i ∉ S, (z.day i).orders = []) ∧
      ∀ (P : Market Φ ℚ) w n, ∑ i ∈ range (n+1), receipt eval Q T g P M B w i =
        (∑ i ∈ range (n+1), share g P i) + 2 * worldProfit P eval (z.toTrader P) w n -
          worldProfit Q eval (sell T g P) w n / B := by
  let f (i) : ExpressibleFeature Φ ℚ := .mul (.const (1/2)) (.sub
    (.mul (.const M) (.mul (keep g i) (.sub (.const 1) (g i))))
    (.mul (.const B⁻¹) (g i)))
  have legal (i) : (f i).rank ≤ i := by
    simp [f, ExpressibleFeature.rank, h.legal, h.keep_rank]
  obtain ⟨z, quiet, price⟩ := script T f legal
  refine ⟨z, fun i miss => quiet i (h.idle i miss).1, fun P w n => ?_⟩
  simp only [worldProfit, mul_sum, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [receipt, share, dayProfit, price, profit_value, value_smul, sell,
    f, ExpressibleFeature.eval, ExpressibleFeature.eval_sub]
  ring

end Plan

end Panel

end Rati.LogicalInduction.Compact
