/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelCash

/-!
# A uniform deadline for an upside witness

The date and live world realizing the gain may depend on the market.
A first cheap quote gives the target immediately. Otherwise all
planned orders sell at a premium, so enough sales suffice.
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

variable (h : Plan W eval Q D ε S T g)

include h

theorem first (fit : Fits D P) (someBuy : ∃ i, (g i).eval P = 0) :
    ∃ i ∈ S, (g i).eval P = 0 ∧ share g P i = 1 := by
  classical
  let i := Nat.find someBuy
  have zero : (g i).eval P = 0 := Nat.find_spec someBuy
  have inside : i ∈ S := by
    by_contra miss
    simp [(h.idle i miss).2, ExpressibleFeature.eval] at zero
  have all (j) (hj : j ≤ i) : (keep g j).eval P = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have one := (h.binary P fit j).resolve_left (Nat.find_min someBuy hj)
      rw [keep, ExpressibleFeature.eval, ih (Nat.le_of_succ_le hj), one, one_mul]
  exact ⟨i, inside, zero, by rw [share, all i le_rfl, zero, sub_zero, one_mul]⟩

theorem target (live : ∀ n, (W.atDay n).Nonempty)
    (pos : 0 < ε) (bp : 0 < B) (mp : 0 < M) (eq : M * (3 * ε) = 1)
    (enough : a < S.card * (ε / B)) (big : a < 1 + M * (1 / 2 - 2 * ε))
    (fit : Fits D P) :
    ∃ n < S.sup id + 1, ∃ w ∈ W.atDay n,
      a < ∑ i ∈ range (n+1), receipt eval Q T g P M B w i := by
  have nn {n} {w} (hw : w ∈ W.atDay n) (i) (hi : i ∈ range (n+1)) :=
    h.receipt_nn pos bp mp eq P hw i (Nat.le_of_lt_succ (mem_range.mp hi))
  by_cases someBuy : ∃ i, (g i).eval P = 0
  · obtain ⟨i, hit, zero, full⟩ := h.first fit someBuy
    obtain ⟨w, hw, high⟩ := (h.buy P i (zero.trans_lt zero_lt_one)).2
    refine ⟨i, Nat.lt_succ_of_le (le_sup (f := id) hit), w, hw,
      lt_of_lt_of_le ?_ (single_le_sum (nn hw) (mem_range.mpr (Nat.lt_succ_self i)))⟩
    rw [receipt, full, zero, zero_mul, zero_div, one_mul, add_zero]
    exact big.trans (add_lt_add_right (mul_lt_mul_of_pos_left high mp) _)
  push Not at someBuy
  let N := S.sup id
  obtain ⟨w, hw⟩ := live N
  have per (i) (hi : i ∈ S) : ε / B ≤ receipt eval Q T g P M B w i := by
    have one := (h.binary P fit i).resolve_left (someBuy i)
    have sale := h.sale P i hi (one.symm ▸ zero_lt_one)
    simpa only [receipt, share, one, sub_self, mul_zero, zero_mul, zero_add, one_mul] using
      div_le_div_of_nonneg_right sale.le bp.le
  have sub : S ⊆ range (N+1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine ⟨N, Nat.lt_succ_self _, w, hw, lt_of_lt_of_le ?_
    (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => nn hw i hi))⟩
  have sales := sum_le_sum per
  rw [sum_const, nsmul_eq_mul] at sales
  exact enough.trans_le sales

theorem trade (live : ∀ n, (W.atDay n).Nonempty)
    (fund : ∀ T : Trader Φ ℚ, (∀ i < m, T i = 0) → UnitOrders W eval T →
      ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit Q eval T w n)
    (delay : ∀ i ∈ S, m ≤ i)
    (pos : 0 < ε) (bp : 0 < B) (mp : 0 < M) (eq : M * (3 * ε) = 1)
    (enough : 2 + 2 * a < S.card * (ε / B)) (big : 2 + 2 * a < 1 + M * (1 / 2 - 2 * ε)) :
    ∃ z, Risk.Backed W eval z ∧ (∀ i < m, (z.day i).orders = []) ∧
      ∃ N : ℕ, ∀ P : Market Φ ℚ, Fits D P →
        ∃ n < N, ∃ w ∈ W.atDay n, a < worldProfit P eval (z.toTrader P) w n := by
  obtain ⟨z, idle, wealth⟩ := h.orders M B
  have miss (i) (hi : i < m) : i ∉ S := fun hit => hi.not_ge (delay i hit)
  have budget (P : Market Φ ℚ) (n) (w) (hw : w ∈ W.atDay n) :
      ∑ i ∈ range (n+1), receipt eval Q T g P M B w i ≤
        2 + 2 * worldProfit P eval (z.toTrader P) w n := by
    have low := fund _ (fun i hi => by simp [sell, (h.idle i (miss i hi)).1])
      (h.sell_unit P) n w hw
    have ge : -1 ≤ worldProfit Q eval (sell T g P) w n / B := by
      rw [le_div_iff₀ bp, neg_one_mul]
      exact low
    rw [wealth]
    linarith only [ge, h.total P (n+1)]
  refine ⟨z, fun P n w hw => ?_, fun i hi => idle i (miss i hi), S.sup id + 1,
    fun P fit => ?_⟩
  · have nn := sum_nonneg (s := range (n+1)) fun i hi =>
      h.receipt_nn pos bp mp eq P hw i (Nat.le_of_lt_succ (mem_range.mp hi))
    linarith only [nn.trans (budget P n w hw)]
  obtain ⟨n, lt, w, hw, win⟩ := h.target live pos bp mp eq enough big fit
  exact ⟨n, lt, w, hw, by linarith only [win.trans_le (budget P n w hw)]⟩

end Plan

end Panel

end Rati.LogicalInduction.Compact
