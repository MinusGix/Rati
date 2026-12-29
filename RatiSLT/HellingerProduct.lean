/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.HellingerBet

/-! # Pathwise Hellinger estimates

Only deterministic sequences enter this argument. Finite cumulative
loss makes both auxiliary products bounded. The first then forces
small realized changes and the second keeps the likelihood away
from zero. Infinite loss forces exponential decay in cumulative loss.
-/

noncomputable section
namespace Rati.SLT.Hellinger
open Rati.Learning Filter Set
open scoped Topology

variable {t h f : ℕ → ℝ} {c : ℝ}

theorem upper_product (hh : ∀ i, h i ≤ 1) (hb : ∃ C > (0 : ℝ), ∀ n,
    (∏ i ∈ Finset.range n, t i) ≤ C * ∏ i ∈ Finset.range n, (1 - h i)) :
    ∃ C > (0 : ℝ), ∀ n,
      (∏ i ∈ Finset.range n, t i) ≤ C * Real.exp (-(∑ i ∈ Finset.range n, h i)) := by
  obtain ⟨C, hc, hC⟩ := hb
  refine ⟨C, hc, fun n => (hC n).trans (mul_le_mul_of_nonneg_left ?_ hc.le)⟩
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i _ => sub_nonneg.mpr (hh i)) fun i _ => ?_
  linarith [Real.add_one_le_exp (-h i)]

theorem product_zero (ht : ∀ i, 0 ≤ t i) (hh : ∀ i, 0 ≤ h i) (hs : ¬ Summable h)
    (hb : ∃ C > (0 : ℝ), ∀ n,
      (∏ i ∈ Finset.range n, t i) ≤ C * Real.exp (-(∑ i ∈ Finset.range n, h i))) :
    Tendsto (fun n => ∏ i ∈ Finset.range n, t i) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := hb
  have he := (not_summable_iff_tendsto_nat_atTop_of_nonneg hh).mp hs
  have hl := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)).const_mul C
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun n => Finset.prod_nonneg fun i _ => ht i) hC

theorem product_bounded (hh : ∀ i, 0 ≤ h i) (hs : Summable h) (hc : 0 ≤ c)
    (hb : ∃ C > (0 : ℝ), ∀ n,
      (∏ i ∈ Finset.range n, f i) ≤ C * ∏ i ∈ Finset.range n, (1 + c * h i)) :
    ∃ M > (0 : ℝ), ∀ n, (∏ i ∈ Finset.range n, f i) ≤ M := by
  obtain ⟨C, hC, hm⟩ := hb
  refine ⟨C * Real.exp (∑' i, c * h i), by positivity, fun n => (hm n).trans ?_⟩
  have ha (i : ℕ) := mul_nonneg hc (hh i)
  refine mul_le_mul_of_nonneg_left ((Real.prod_one_add_le_exp_sum _ ha).trans ?_) hC.le
  exact Real.exp_le_exp.mpr (Summable.sum_le_tsum _ (fun i _ => ha i) (hs.mul_left c))

theorem realized_summable (hb : ∃ M > (0 : ℝ), ∀ n,
    (∏ i ∈ Finset.range n, control (t i)) ≤ M) :
    Summable (fun i => (t i - 1) ^ 2) := by
  obtain ⟨M, _, hm⟩ := hb
  refine summable_of_sum_range_le (c := M - 1) (fun i => sq_nonneg _) fun n => ?_
  rw [le_sub_iff_add_le]
  refine le_trans ?_ (hm n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ, control]
    have hn : 0 ≤ ∑ i ∈ Finset.range n, (t i - 1) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hp : 1 ≤ ∏ i ∈ Finset.range n, control (t i) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg (t n - 1))]

theorem product_lower (ht : ∀ i, 0 < t i) (hs : Summable (fun i => (t i - 1) ^ 2))
    (hb : ∃ M > (0 : ℝ), ∀ n, (∏ i ∈ Finset.range n, hedge (t i)) ≤ M) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ (∏ i ∈ Finset.range n, t i) := by
  obtain ⟨M, hM, hm⟩ := hb
  obtain ⟨k, hk⟩ := eventually_atTop.1
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))
  let A (n : ℕ) := ∏ i ∈ Finset.range n, t i * hedge (t i)
  have ha : 0 < A k := Finset.prod_pos fun i _ => mul_pos (ht i) (hedge_pos _)
  refine ⟨A k / M, div_pos ha hM, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  apply (div_le_iff₀ hM).mpr
  have hl : A k ≤ A n := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hz : 1 / 2 ≤ t n := by nlinarith [show (t n - 1) ^ 2 < 1 / 4 from hk n hn]
      rw [show A (n + 1) = A n * (t n * hedge (t n)) from Finset.prod_range_succ _ _]
      exact ih.trans (le_mul_of_one_le_right (ha.le.trans ih) (hedge_lower hz))
  refine hl.trans ?_
  unfold A
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul_of_nonneg_left (hm n) (Finset.prod_nonneg fun i _ => (ht i).le)

end Rati.SLT.Hellinger
