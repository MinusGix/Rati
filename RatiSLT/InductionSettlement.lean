/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InductionMarket

/-!
# When gains can be kept

With summable nonnegative discounts even an unbounded, clairvoyant
choice of shares has bounded settled upside if it has a common loss
floor. For divergent discounts a single share every day suffices.
A bound on short sales alone makes the two exploit tests agree.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Rati.LogicalInduction Forecast Filter Finset

variable {d q : Pay}

theorem Settled.iff_bounded_short {A : ℝ} (ha : ∀ n, -A ≤ q n) :
    Settled d q ↔ Exploit d q := by
  refine ⟨Settled.exploit, fun he => ⟨he.1, fun M => ?_⟩⟩
  obtain ⟨n, w, hw, hn⟩ := he.2 (M + |A|)
  rw [mark d q hw] at hn
  refine ⟨n+1, ?_⟩
  split at hn <;> linarith [ha n, le_abs_self A, abs_nonneg A]

private theorem step_bound {a b z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 2)
    (hb : 0 ≤ b) (h : b ≤ a + b * z) : b ≤ a * Real.exp (2*z) := by
  have hi : b * (1-z) ≤ a := by linarith
  have ha : 0 ≤ a := le_trans (mul_nonneg hb (by linarith)) hi
  calc
    b ≤ b * ((1-z)*(2*z+1)) := by
      apply le_mul_of_one_le_right hb
      nlinarith [mul_nonneg hz (sub_nonneg.mpr hz')]
    _ ≤ a * (2*z+1) := by rw [← mul_assoc]; gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) ha

/-- A common capital bound for a single share or a whole portfolio.
Initial days may be arbitrary. The increment uses capital **after**
the new trade has been booked. -/
theorem growth_bound {f : Pay} (hd : ∀ n, 0 ≤ d n) (hs : Summable d)
    (ht : ∀ᶠ n in atTop, 0 ≤ f (n + 1) ∧ f (n + 1) ≤ f n + f (n + 1) * d n) :
    ∃ K : ℝ, ∀ n, f n ≤ K := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hs.tendsto_atTop_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and ht)
  obtain ⟨i, _, hi⟩ := (range (N + 1)).exists_max_image f (nonempty_range_iff.mpr
    (Nat.succ_ne_zero N))
  let M := |f i|
  have hM : 0 ≤ M := abs_nonneg _
  have initial (n : ℕ) (hn : n ≤ N) :
      f n ≤ M * Real.exp (2 * ∑ j ∈ range n, d j) := by
    have e := hi n (mem_range.mpr (Nat.lt_succ_of_le hn))
    have l : 1 ≤ Real.exp (2 * ∑ j ∈ range n, d j) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (sum_nonneg fun j _ => hd j))
    exact (e.trans (le_abs_self _)).trans (le_mul_of_one_le_right hM l)
  have cap (n : ℕ) : f n ≤ M * Real.exp (2 * ∑ j ∈ range n, d j) := by
    induction n with
    | zero => exact initial _ (Nat.zero_le _)
    | succ n ih =>
      rcases lt_or_ge n N with en|en
      · exact initial _ en
      obtain ⟨hz, hb, h⟩ := hN n en
      rw [sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
      exact (step_bound (hd n) hz hb h).trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  refine ⟨M * Real.exp (2 * ∑' j, d j), fun n => ?_⟩
  exact (cap n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => hd i)) (by norm_num))) hM)

theorem funded_bound (hd : ∀ n, 0 ≤ d n) (hs : Summable d) (hf : Funded d q) :
    ∃ K : ℝ, ∀ n, profit d q n ≤ K := by
  obtain ⟨B, hb⟩ := funded_iff.mp hf
  let f := fun n => B + profit d q n
  have h (n : ℕ) : 0 ≤ f (n + 1) ∧ f (n + 1) ≤ f n + f (n + 1) * d n := by
    have l := mul_le_mul_of_nonneg_right
      (show q n ≤ B + profit d q (n + 1) by linarith [(hb n).2]) (hd n)
    unfold f
    constructor <;> linarith [(hb n).1, profit_succ d q n]
  obtain ⟨K, hk⟩ := growth_bound hd hs (Eventually.of_forall h)
  exact ⟨K - B, fun n => by rw [le_sub_iff_add_le, add_comm]; exact hk n⟩

theorem settled_iff (hd : ∀ n, 0 ≤ d n) :
    (∃ q, Settled d q) ↔ ¬ Summable d := by
  constructor
  · rintro ⟨q, hq⟩ hs
    obtain ⟨K, hK⟩ := funded_bound hd hs hq.1
    obtain ⟨n, hn⟩ := hq.2 K
    exact hn.not_ge (hK n)
  · exact fun hs => ⟨_, buy_settled hd hs⟩

theorem efficient_settled_iff (hd : ∀ n, 0 ≤ d n) :
    (∃ q, Efficient q ∧ Settled d q) ↔ ¬ Summable d :=
  ⟨fun ⟨q, _, hs⟩ => (settled_iff hd).mp ⟨q, hs⟩,
   fun h => ⟨_, efficient_buy, buy_settled hd h⟩⟩

theorem limited_iff (hd : ∀ n, 0 ≤ d n) :
    (∃ q, (∃ A : ℝ, ∀ n, -A ≤ q n) ∧ Exploit d q) ↔ ¬ Summable d := by
  constructor
  · rintro ⟨q, ⟨A, ha⟩, he⟩
    exact (settled_iff hd).mp ⟨q, (Settled.iff_bounded_short ha).mpr he⟩
  · exact fun h => ⟨_, ⟨0, fun _ => by norm_num⟩, (buy_settled hd h).exploit⟩

end Rati.SLT.Disclosure
