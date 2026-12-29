/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledOrders
import RatiSLT.ResponseMoments

/-! # One score per panel, with uniformly bounded variance

Use a product of block averages, normalized by the square root
of the effective sample size. The normalization lets independent
panels of arbitrary sizes enter the affine estimation theorem.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}

/-- Use all k blocks when possible. Otherwise observe the linked
moment of the lowest positive order with the same parity. -/
def scoreOrder (k m : ℕ) := if k ≤ m then k else width k

theorem scoreOrder_pos (hk : 0 < k) (m : ℕ) : 0 < scoreOrder k m := by
  unfold scoreOrder
  split
  · exact hk
  exact width_pos _

theorem scoreOrder_le (hk : 0 < k) (m : ℕ) : scoreOrder k m ≤ k := by
  unfold scoreOrder
  split
  · exact le_rfl
  exact width_le hk

def panelMean (j m N : ℕ) (d : ℝ) (μ : Population) :=
  if j ≤ m ∧ 0 < d ∧ 0 < N then √(effective j m N d) * scaledMoment d j μ else 0

theorem panelMean_continuous (j m N : ℕ) (d : ℝ) : Continuous (panelMean j m N d) := by
  unfold panelMean
  split
  · have ht : Continuous tanh :=
      continuous_iff_continuousAt.mpr fun x => (link_analytic x).continuousAt
    exact continuous_const.mul (continuous_populationMean
      (((ht.comp (continuous_const.mul continuous_subtype_val)).div_const d).pow j))
  exact continuous_const

theorem panelMean_mix (j m N : ℕ) (d : ℝ) (μ ν : Population) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (he : u + v = 1) :
    panelMean j m N d (populationMix μ ν hu hv he) =
      u * panelMean j m N d μ + v * panelMean j m N d ν := by
  unfold panelMean scaledMoment
  split
  · rw [populationMean_mix μ ν hu hv he (scaled_integrable _ _ _) (scaled_integrable _ _ _)]
    ring
  ring

theorem normalized_score (hj : 0 < j) (m N : ℕ) (d : ℝ) :
    ∃ t : (Fin N → Row m) → ℝ, ∀ μ : Population,
      (((records m d).population μ).iid N).expect t = panelMean j m N d μ ∧
      (((records m d).population μ).iid N).expect
        (fun w => (t w - panelMean j m N d μ) ^ 2) ≤ (1 + 2 * j) ^ j := by
  by_cases h : j ≤ m ∧ 0 < d ∧ 0 < N
  · obtain ⟨hm, hd, hn⟩ := h
    obtain ⟨f, hf, hv⟩ := block_guarantee hj hm hd
    refine ⟨fun w => √(effective j m N d) * ProbDist.sampleAverage f w, fun μ => ?_⟩
    let p := (records m d).population μ
    have he : p.expect f = scaledMoment d j μ := by
      unfold p
      rw [population, average_expect]
      simp_rw [hf]
      rfl
    have hE := effective_nonneg j m N d
    simp only [panelMean, ite_eq_left (show j ≤ m ∧ 0 < d ∧ 0 < N from ⟨hm, hd, hn⟩), ← he]
    constructor
    · rw [ProbDist.expect_const_mul, ProbDist.expect_sampleAverage _ _ hn]
    simp only [← mul_sub, mul_pow, sq_sqrt hE]
    change (p.iid N).expect (fun w => effective j m N d *
      (ProbDist.sampleAverage f w - p.expect f) ^ 2) ≤ _
    rw [ProbDist.expect_const_mul, ProbDist.variance_sampleAverage _ _ hn,
      effective, mul_comm (N : ℝ), mul_assoc, mul_div_cancel₀ _ (by positivity), mul_comm]
    refine le_trans ?_ (hv μ)
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _))
      (pow_nonneg (le_min zero_le_one (info_pos (hj.trans_le hm) hd).le) _)
  refine ⟨fun _ => 0, fun μ => ?_⟩
  simp only [panelMean, ite_eq_right h, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, ProbDist.expect_const, true_and]
  positivity

def Schedule.scoreMean (S : Schedule) (k i : ℕ) :=
  panelMean (scoreOrder k (S.m i)) (S.m i) (S.N i) (S.d i)

theorem panel_scores (S : Schedule) (hk : 0 < k) :
    ∃ t : Rule S.Data ℝ,
      (∀ i μ, (S.experiments i μ).expect (t i) = S.scoreMean k i μ) ∧
      ∀ i μ, (S.experiments i μ).expect (fun w => (t i w - S.scoreMean k i μ) ^ 2) ≤
        (1 + 2 * k) ^ k := by
  choose t ht using fun i =>
    normalized_score (scoreOrder_pos hk (S.m i)) (S.m i) (S.N i) (S.d i)
  refine ⟨t, fun i μ => (ht i μ).1, fun i μ => (ht i μ).2.trans ?_⟩
  have hu := scoreOrder_le hk (S.m i)
  exact (pow_le_pow_left₀ (by positivity) (add_le_add_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by norm_num : (0 : ℝ) ≤ 2)) 1) _).trans
    (pow_le_pow_right₀ (by simp) hu)

end Rati.SLT.DiscountProbe.FreshPanel
