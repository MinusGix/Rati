/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderUniform

/-!
# Regularity is exactly uniform approximation in total profit

Hold the past fixed and vary today's discount. For any adaptive policy
the earlier profit is constant and today's expression is Lipschitz.
For a diagonal rule, the difference of its two possible settlements is
exactly the quantity it trades. Thus even an approximation that is tested
only on plausible worlds forces uniform continuity of that quantity.
The approximating policies may hold arbitrary portfolios.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open Adaptive OpenFrontier

variable {n : ℕ} {δ : ℚ} {A P Q : Market ℕ ℚ} {f : Rule}

private theorem policy_bound (p : Policy ℕ) (w : ℕ → Bool)
    (preP : ∀ i < n, A i = P i) (preQ : ∀ i < n, A i = Q i)
    (unitP : ∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) (unitQ : ∀ i j, 0 ≤ Q i j ∧ Q i j ≤ 1)
    (nn : 0 ≤ δ) (near : ∀ j, |P n j - Q n j| ≤ δ) :
    |worldProfit P bitPayoff (p.toTrader P) w n - worldProfit Q bitPayoff (p.toTrader Q) w n| ≤
      (((p.freeze A).day n).lip + ((p.freeze A).day n).l1Bound) * δ := by
  have same (i) (hi : i < n) : P i = Q i := (preP i hi).symm.trans (preQ i hi)
  have previous : ∑ i ∈ Finset.range n, dayProfit P bitPayoff (p.toTrader P) w i =
      ∑ i ∈ Finset.range n, dayProfit Q bitPayoff (p.toTrader Q) w i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have lt := Finset.mem_range.mp hi
    have eq := p.isCausal P Q i fun j le => same j (le.trans_lt lt)
    rw [dayProfit, dayProfit, eq, portfolioProfit, portfolioProfit, same i lt]
  have unit (j : ℕ) : 0 ≤ bitPayoff w j ∧ bitPayoff w j ≤ 1 := by
    unfold bitPayoff
    split <;> simp
  rw [worldProfit, worldProfit, Finset.sum_range_succ, Finset.sum_range_succ, previous,
    add_sub_add_left_eq_sub, dayProfit, dayProfit, ← p.trader_replay preP n le_rfl,
    ← p.trader_replay preQ n le_rfl]
  exact ((p.freeze A).day n).abs_profit_sub_le n (bitPayoff w) unit unitP unitQ
    ((p.freeze A).causal n) same nn (fun j _ => near j)

private def yes : ℕ → Bool := fun _ => true

private def no (n i : ℕ) : Bool := decide (i < n)

private theorem yes_mem (n : ℕ) : yes ∈ bits.atDay n := fun _ _ => rfl

private theorem no_mem (n : ℕ) : no n ∈ bits.atDay n := fun i hi => by simp [no, hi]

private theorem recover (f : Rule) (P : Market ℕ ℚ) (n : ℕ) :
    f (history P n) (discount P n) =
      worldProfit P bitPayoff (trade f P) yes n - worldProfit P bitPayoff (trade f P) (no n) n := by
  have positive := wealth 0 f P n (yes_mem n)
  have negative := wealth 0 f P n (no_mem n)
  simp only [yes, zero_add, ↓reduceIte, history] at positive
  simp only [no, zero_add, decide_eq_true_eq, lt_self_iff_false, ↓reduceIte, branch] at negative
  rw [positive, negative]
  ring

private theorem close_through {a b c d ε : ℚ}
    (left : |b - a| ≤ ε / 8) (middle : |b - c| ≤ ε / 4) (right : |c - d| ≤ ε / 8) :
    |a - d| ≤ ε / 2 := by
  rw [abs_sub_comm] at left
  linarith only [left, middle, right, abs_sub_le a b c, abs_sub_le a c d]

/-- Regularity is necessary and sufficient for arbitrarily accurate uniform
approximation of cumulative profit by adaptive policies. The market is
arbitrary in the unit cube, and only plausible settlements are tested. -/
theorem regular_iff_policy :
    Regular f ↔ ∀ ε : ℚ, 0 < ε → ∃ p : Policy ℕ, ∀ P : Market ℕ ℚ,
      (∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) → ∀ n, ∀ w ∈ bits.atDay n,
        |worldProfit P bitPayoff (p.toTrader P) w n - worldProfit P bitPayoff (trade f P) w n| ≤
          ε := by
  constructor
  · intro reg ε pos
    obtain ⟨p, close⟩ := reg.policy pos
    exact ⟨p, fun P unit n w _ => close P (fun i => unit i i) n w⟩
  intro approx s valid ε pos
  obtain ⟨p, close⟩ := approx (ε / 8) (by positivity)
  obtain ⟨R, unitR, past⟩ := history_realized valid
  let t := s.length
  let M (x : ℚ) : Market ℕ ℚ := fun i _ => if i = t then 1 - x else R i i
  have unit (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1) : ∀ i j, 0 ≤ M x i j ∧ M x i j ≤ 1 := by
    intro i j
    unfold M
    split
    · exact ⟨sub_nonneg.mpr hi, sub_le_self _ lo⟩
    exact unitR i
  have fixed (x : ℚ) (i : ℕ) (lt : i < t) : M 0 i = M x i := by
    funext j
    simp [M, lt.ne]
  let D := (p.freeze (M 0)).day t
  let L := D.lip + D.l1Bound
  have lp : 0 < L + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg D.lip_nonneg D.l1Bound_nonneg) zero_lt_one
  let δ := ε / 4 / (L + 1)
  have dp : 0 < δ := by unfold δ; positivity
  have cap : L * δ ≤ ε / 4 := by
    calc
      _ ≤ (L + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le
      _ = _ := by rw [mul_comm]; exact div_mul_cancel₀ _ lp.ne'
  let gain (x : ℚ) (w : ℕ → Bool) := worldProfit (M x) bitPayoff (trade f (M x)) w t
  have amount (x : ℚ) : f s x = gain x yes - gain x (no t) := by
    have same : history (M x) t = s :=
      (history_congr (Q := R) fun i hi => by simp [M, hi.ne]).trans past
    have today : discount (M x) t = x := by simp [discount, M]
    exact (congrArg₂ f same today).symm.trans (recover f (M x) t)
  refine ⟨δ, dp, fun d d0 d1 e e0 e1 near => ?_⟩
  have current (j : ℕ) : |M d t j - M e t j| ≤ δ := by
    rw [show M d t j - M e t j = -(d - e) by simp [M], abs_neg]
    exact near
  have controlled (w : ℕ → Bool) (hw : w ∈ bits.atDay t) :
      |gain d w - gain e w| ≤ ε / 2 := by
    have ud := unit d d0 d1
    have ue := unit e e0 e1
    exact close_through (close (M d) ud t w hw)
      ((policy_bound p w (fixed d) (fixed e) ud ue dp.le current).trans cap)
      (close (M e) ue t w hw)
  obtain ⟨ya, yb⟩ := abs_le.mp (controlled yes (yes_mem t))
  obtain ⟨na, nb⟩ := abs_le.mp (controlled (no t) (no_mem t))
  rw [amount, amount, abs_le]
  constructor <;> linarith only [ya, yb, na, nb]

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
