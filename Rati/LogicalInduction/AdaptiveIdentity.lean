/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveRates

/-!
# A cheaper exact firm check when every critic tests an identity

An equality in all plausible worlds lets us compute every critic's profit
without visiting the worlds. Nonnegative profits mean that no budget copy
is damped. This specialization requires *all* active policies to have this
form. Each identity and its leverage can be selected from past quotations.
-/

namespace Rati.LogicalInduction.AdaptiveTests.Identity

open Adaptive Existence MovingClaims

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

def policies (audits : ℕ → Audit Φ) (k : ℕ) := critic (audits k)

/-- Executable at any date. The number of losses evaluated is exactly n+1. -/
def charge (audits : ℕ → Audit Φ) (h : Market Φ ℚ) (n : ℕ) (v : Φ → ℚ) :=
  ∑ k ∈ Finset.range (n+1), (1/2 : ℚ)^(k+1) * (selected (audits k) h n).loss v

def accepts (audits : ℕ → Audit Φ) (h : Market Φ ℚ) (n : ℕ) (v : Φ → ℚ) : Bool :=
  decide (charge audits h n v ≤ (1/2 : ℚ)^(n+1))

theorem profit_eq (a : Audit Φ) (P : Market Φ ℚ) (w : World) (n : ℕ)
    (identity : (selected a P n).quote (eval w) = (selected a P n).upper) :
    dayProfit P eval ((critic a).toTrader P) w n = (selected a P n).loss (P n) := by
  rw [show (critic a).toTrader P = (Test.strategy (selected a P)).toTrader P from rfl,
      Test.profit, identity]
  unfold Test.loss Test.excess
  rcases le_total 0 ((selected a P n).quote (P n) - (selected a P n).upper) with h | h
  · rw [max_eq_right h, sq, mul_assoc]
  · simp [max_eq_left h]

variable [DecidableEq Φ]

/-- The identities need only hold along the supplied history and only
for the potential worlds on the date of each test. -/
theorem accepts_iff (fp : FiniteProjectionStream W eval) (audits : ℕ → Audit Φ)
    (h : Market Φ ℚ) (n : ℕ) (v : Φ → ℚ) (live : (W.atDay n).Nonempty)
    (identity : ∀ k ≤ n, ∀ d ≤ n, ∀ w ∈ W.atDay d,
      (selected (audits k) h d).quote (eval w) = (selected (audits k) h d).upper) :
    accepts audits h n v = true ↔
      Proposer.passes fp (freeze (policies audits) h) h n v = true := by
  let P := spliceMarket h n v
  have past : ∀ d < n, h d = P d := fun d hd => (spliceMarket_eq_of_lt h n v hd).symm
  have gain (k) (hk : k ≤ n) (d) (hd : d ≤ n) (w) (hw : w ∈ W.atDay d) :
      dayProfit P eval ((policies audits k).toTrader P) w d =
        (selected (audits k) h d).loss (P d) := by
    have agree := selected_agree (audits k) (P := h) (Q := P)
      (show ∀ i < d, h i = P i from fun i hi => past i (hi.trans_le hd))
    rw [policies, profit_eq, ← agree]
    rw [← agree]
    exact identity k hk d hd w hw
  have safe (k) (hk : k ≤ n) (m) (hm : m ≤ n) (w) (hw : w ∈ W.atDay m) :
      -1 < worldProfit P eval (shiftTrader k ((policies audits k).toTrader P)) w m := by
    apply lt_of_lt_of_le (by norm_num : (-1 : ℚ) < 0)
    apply Finset.sum_nonneg
    intro d hd
    have le := Nat.le_of_lt_succ (Finset.mem_range.mp hd)
    by_cases active : k ≤ d
    · simpa only [dayProfit, shiftTrader, active, ↓reduceIte] using
        (show 0 ≤ dayProfit P eval ((policies audits k).toTrader P) w d by
          rw [gain k hk d (le.trans hm) w (W.anti le hw), Test.loss]
          exact mul_nonneg (selected (audits k) h d).nonneg (sq_nonneg _))
    · simp [dayProfit, shiftTrader, active]
  have today : P n = v := spliceMarket_self h n v
  have same (w) (hw : w ∈ W.atDay n) :
      (∑ k ∈ Finset.range (n+1), (1/2 : ℚ)^(k+1) *
        dayProfit P eval ((policies audits k).toTrader P) w n) = charge audits h n v := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [gain k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) n le_rfl w hw, today]
  have iff := passes_iff_full fp (policies audits) P h n past safe
  rw [today] at iff
  rw [accepts, decide_eq_true_eq, iff]
  exact ⟨fun ok w hw => (same w hw).trans_le ok, fun ok => by
    obtain ⟨w, hw⟩ := live
    exact (same w hw).symm.trans_le (ok w hw)⟩

end Rati.LogicalInduction.AdaptiveTests.Identity
