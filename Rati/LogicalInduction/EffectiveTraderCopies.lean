/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderCopiesModel

/-!
# Safety of the Boolean copies market against computable traders

Constant worlds bound the value of the entire portfolio at the market
price. Single flips then bound the position in each valid copy. A large
profit therefore needs a large group. Below the barrier, every payoff
vector for that group has a complementary vector, so the gain there
cannot exceed the loss limit. A computable exploiter would give a
computable function reaching the barrier at every index.
-/

namespace Rati.LogicalInduction.Universal.Effective.Copies

open Finset
open scoped Groups.Program

variable {q : Portfolio Claim ℚ} {B : ℚ}

private theorem flipped (g : Group) (S : Finset ℕ) (q : Portfolio Claim ℚ) :
    value (pattern g S) q = ∑ i ∈ S, q (g, i) := by
  have eq (j : Claim) : pattern g S j = ∑ i ∈ S, (if j = (g, i) then 1 else 0) := by
    rcases j with ⟨h, x⟩
    by_cases same : h = g <;> simp [pattern, same]
  simp only [value, Finsupp.sum, eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases zero : q (g, i) = 0 <;> simp [mul_ite, Finsupp.mem_support_iff, zero]

private theorem account (q : Portfolio Claim ℚ) (w : Outcome) :
    portfolioProfit price payoff q w 0 =
      if w.2.1 then value (price 0) q - ∑ i ∈ flips w, q (w.1, i)
      else (∑ i ∈ flips w, q (w.1, i)) - value (price 0) q := by
  rw [profit_value, ← flipped]
  cases b : w.2.1
  · simp only [value, Finsupp.sum, payoff, b, Bool.false_eq_true, ite_false]
  have eq : value (payoff w) q =
      value (price 0) q + value (price 0) q - value (pattern w.1 (flips w)) q := by
    simp only [value, Finsupp.sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [payoff, b, ite_true, price]
    ring
  rw [eq, ite_eq_left rfl]
  ring

/-- Swapping the background bit preserves the flip set below the barrier.
A disabled whole-group flip is paired with a plain background. -/
private theorem paired (w : Outcome) (low : w.1.2 < barrier w.1.1) :
    ∃ v : Outcome, v.1 = w.1 ∧ v.2.1 = !w.2.1 ∧ flips v = flips w := by
  obtain ⟨g, b, all, s⟩ := w
  cases all
  · exact ⟨(g, !b, false, s), rfl, rfl, rfl⟩
  cases b
  · obtain ⟨t, seen⟩ := (lt_barrier_iff g.1 g.2).mp low
    exact ⟨(g, true, true, t), rfl, rfl, by simp [flips, seen]⟩
  by_cases seen : g.2 < approx g.1 s
  · exact ⟨(g, false, true, s), rfl, rfl, by simp [flips, seen]⟩
  exact ⟨(g, false, false, g.1 + 2), rfl, rfl, by simp [flips, seen]⟩

private theorem small (risk : ∀ v, -B ≤ portfolioProfit price payoff q v 0)
    (w : Outcome) (low : w.1.2 < barrier w.1.1) : portfolioProfit price payoff q w 0 ≤ B := by
  obtain ⟨v, g, b, eq⟩ := paired w low
  have h := risk v
  rw [account, eq, g, b] at h
  rw [account]
  cases bit : w.2.1 <;> simp [bit] at h ⊢ <;> linarith

/-- Each valid copy may flip in either direction. Constant backgrounds
and these singleton flips bound the amount held in every valid copy. -/
private theorem size (pos : 0 ≤ B) (risk : ∀ v, -B ≤ portfolioProfit price payoff q v 0)
    (w : Outcome) :
    portfolioProfit price payoff q w 0 ≤ B + (w.1.1 + 2 : ℚ) * (2 * B) := by
  have base : |value (price 0) q| ≤ B := by
    have a := risk (w.1, false, false, w.1.1 + 2)
    have b := risk (w.1, true, false, w.1.1 + 2)
    simp only [account, flips, Bool.false_eq_true, ite_true, ite_false, lt_self_iff_false,
      sum_empty, zero_sub, sub_zero] at a b
    exact abs_le.mpr ⟨b, neg_le_neg_iff.mp a⟩
  have copy (i) (hi : i ∈ flips w) : |q (w.1, i)| ≤ 2 * B := by
    have valid_i := mem_range.mp (valid w hi)
    have a := risk (w.1, false, false, i)
    have b := risk (w.1, true, false, i)
    simp only [account, flips, Bool.false_eq_true, ite_true, ite_false, valid_i,
      sum_singleton] at a b
    obtain ⟨lo, up⟩ := abs_le.mp base
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have total : |∑ i ∈ flips w, q (w.1, i)| ≤ (w.1.1 + 2 : ℚ) * (2 * B) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum copy).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have count := (card_le_card (valid w)).trans_eq (card_range _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
  rw [account]
  obtain ⟨a, b⟩ := abs_le.mp base
  obtain ⟨c, d⟩ := abs_le.mp total
  split <;> linarith

private theorem beyond (pos : 0 ≤ B) (risk : ∀ v, -B ≤ portfolioProfit price payoff q v 0)
    (w : Outcome) (k : ℕ)
    (high : B + (k + 2 : ℚ) * (2 * B) < portfolioProfit price payoff q w 0) :
    barrier k ≤ w.1.2 := by
  have next : k < w.1.1 := by
    by_contra! le
    have bound : (w.1.1 + 2 : ℚ) ≤ k + 2 := by exact_mod_cast Nat.add_le_add_right le 2
    exact high.not_ge ((size pos risk w).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right bound (by positivity)) _))
  refine (barrier_strict next).le.trans (le_of_not_gt fun low => ?_)
  exact high.not_ge ((small risk w low).trans (le_add_of_nonneg_right (by positivity)))

/-- This market is safe against every computable schedule. -/
theorem safe : IsLogicalInductorStream worlds payoff (schedules Claim) price := by
  rintro T ht ⟨⟨b, risk⟩, big⟩
  have live : REPred (fun x : ℕ × Outcome => x.2 ∈ worlds.atDay x.1) := true_re _
  obtain ⟨f, comp, gain⟩ := witnesses payoff_prim.to_comp price_prim.to_comp live ht big
  let B := |b|
  let target (k : ℕ) := B + (k + 2 : ℚ) * (2 * B)
  have aim : Computable target :=
    Groups.Program.add_prim.to_comp.comp (Computable.const B)
      (Groups.Program.mul_prim.to_comp.comp
        (Groups.Program.add_prim.to_comp.comp natCast_prim.to_comp (Computable.const 2))
        (Computable.const (2 * B)))
  have eff : Computable (fun k => (f (target k)).2.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.snd.comp (comp.comp aim)))
  obtain ⟨N, large⟩ := barrier_dominates _ eff
  let n := (f (target N)).1
  let w := (f (target N)).2
  let q := ∑ i ∈ range (n + 1), T i
  have staticProfit (v) : worldProfit price payoff T v n = portfolioProfit price payoff q v 0 :=
    const_profit T (price 0) payoff v n
  have low (v) : -B ≤ portfolioProfit price payoff q v 0 :=
    ((neg_le_neg (le_abs_self b)).trans (risk n v trivial)).trans_eq (staticProfit v)
  exact (large N le_rfl).not_ge (beyond (abs_nonneg b) low w N
    ((gain (target N)).2.trans_eq (staticProfit w)))

end Rati.LogicalInduction.Universal.Effective.Copies
