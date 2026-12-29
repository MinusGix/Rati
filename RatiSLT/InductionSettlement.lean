/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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

theorem funded_bound (hd : ∀ n, 0 ≤ d n) (hs : Summable d) (hf : Funded d q) :
    ∃ K : ℝ, ∀ n, profit d q n ≤ K := by
  obtain ⟨B, hb⟩ := funded_iff.mp hf
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1 / 2)))
  obtain ⟨i, _, hi⟩ := (range (N+1)).exists_max_image (profit d q) (nonempty_range_iff.mpr
    (Nat.succ_ne_zero N))
  let M := |B + profit d q i|
  have hM : 0 ≤ M := abs_nonneg _
  have initial (n : ℕ) (hn : n ≤ N) :
      B + profit d q n ≤ M * Real.exp (2 * ∑ j ∈ range n, d j) := by
    have e := hi n (mem_range.mpr (Nat.lt_succ_of_le hn))
    have l : 1 ≤ Real.exp (2 * ∑ j ∈ range n, d j) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (sum_nonneg fun j _ => hd j))
    exact (show B + profit d q n ≤ M from
      (add_le_add_right e B).trans (le_abs_self _)).trans (le_mul_of_one_le_right hM l)
  have cap (n : ℕ) : B + profit d q n ≤ M * Real.exp (2 * ∑ j ∈ range n, d j) := by
    induction n with
    | zero => exact initial _ (Nat.zero_le _)
    | succ n ih =>
      rcases lt_or_ge n N with en|en
      · exact initial _ en
      have h : B + profit d q (n+1) ≤ (B + profit d q n) * Real.exp (2*d n) := by
        apply step_bound (hd n) (hN n en) (by linarith [(hb n).1])
        have l := mul_le_mul_of_nonneg_right
          (show q n ≤ B + profit d q (n+1) by linarith [(hb n).2]) (hd n)
        linarith [profit_succ d q n]
      rw [sum_range_succ, mul_add, Real.exp_add, ← mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)
  refine ⟨M * Real.exp (2 * ∑' j, d j) - B, fun n => ?_⟩
  rw [le_sub_iff_add_le, add_comm]
  exact (cap n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun i _ => hd i)) (by norm_num))) hM)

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
