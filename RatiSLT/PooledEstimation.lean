/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AffineEstimation
import RatiSLT.ParityContrast
import RatiSLT.PooledScores

/-! # Uniform moment estimation from accumulated independent panels

The panel statistic uses only a single scaled moment in each
period. For every fixed pair differing at order k its squared
mean gap dominates the effective contribution at order k. The
affine estimation theorem chooses common weights for all pairs.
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

theorem short_gap_bound {c : ℝ} (hk : 0 < k) (hm : m < k) (hd : 0 < d)
    (hc : 0 < c) {x : ℝ} (h : c * d ^ k ≤ |x|) :
    c ^ 2 / (k : ℝ) ^ k * min 1 (info m d) ^ k ≤ x ^ 2 := by
  have hi : 0 ≤ info m d := by unfold info; positivity
  calc
    _ ≤ c ^ 2 / (k : ℝ) ^ k * ((k : ℝ) * d ^ 2) ^ k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm.le) (sq_nonneg _))
    _ = (c * d ^ k) ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 k]
      field_simp
    _ ≤ x ^ 2 := sq_le_sq.mpr ((abs_of_pos (by positivity : 0 < c * d ^ k)).trans_le h)

private theorem short_score_gap (hk : 0 < k) (hm : width k ≤ m) (hm' : m < k)
    (hd : 0 < d) (hd' : d ≤ 1) {c : ℝ} (hc : 0 < c)
    (h : c * d ^ k ≤ |linkedMoment d (width k) μ - linkedMoment d (width k) ν|) :
    c ^ 2 / (k : ℝ) ^ k * min 1 (info m d) ^ k ≤
      min 1 (info m d) ^ width k *
        (scaledMoment d (width k) μ - scaledMoment d (width k) ν) ^ 2 := by
  have hi := info_pos ((width_pos k).trans_le hm) hd
  refine (short_gap_bound hk hm' hd hc h).trans ?_
  rw [linked_scaled hd.ne', linked_scaled hd.ne', ← sub_mul, mul_pow, mul_comm,
    ← pow_mul, mul_comm (width k) 2, pow_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _)
    (le_min (pow_le_one₀ hd.le hd') ?_) _) (sq_nonneg _)
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast (width_pos k).trans_le hm)

theorem pooled_contrast (hk : 0 < k) (hn : moment k μ ≠ moment k ν) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ m N,
      c * pooledWeight k m N d ≤
        (panelMean (scoreOrder k m) m N d μ - panelMean (scoreOrder k m) m N d ν) ^ 2 := by
  obtain ⟨a, ha, ha'⟩ := scaled_separation hn
  obtain ⟨b, hb, hb'⟩ := parity_contrast hn
  refine ⟨min (a ^ 2) (b ^ 2 / (k : ℝ) ^ k), by positivity, ?_⟩
  filter_upwards [ha', hb', self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with d h₁ h₂ hd hd' m N
  change 0 < d at hd
  by_cases hw : width k ≤ m
  · rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [pooledWeight, ite_eq_left hw, effective, Nat.cast_zero, zero_mul, mul_zero]
      exact sq_nonneg _
    have hm : scoreOrder k m ≤ m := by unfold scoreOrder; split <;> assumption
    have hx : scoreOrder k m ≤ m ∧ 0 < d ∧ 0 < N := ⟨hm, hd, hN⟩
    have hi := info_pos ((width_pos k).trans_le hw) hd
    rw [pooledWeight, ite_eq_left hw, panelMean, panelMean, ite_eq_left hx, ite_eq_left hx,
      ← mul_sub, mul_pow, sq_sqrt (effective_nonneg _ _ _ _), effective, effective,
      mul_left_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold scoreOrder
    split
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
        (sq_le_sq.mpr ((abs_of_pos ha).trans_le h₁))) (by positivity)
    rename_i hm'
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
      (short_score_gap hk hw (lt_of_not_ge hm') hd (le_of_lt hd') hb h₂)
  rw [pooledWeight, ite_eq_right hw, mul_zero]
  exact sq_nonneg _

theorem Pooled.score_gap (h : Pooled S k) (hs : Vanishing S) (hk : 0 < k)
    (hn : moment k μ ≠ moment k ν) :
    ¬ Summable (fun i => (S.scoreMean k i μ - S.scoreMean k i ν) ^ 2) := by
  intro hh
  obtain ⟨c, hc, ht⟩ := pooled_contrast hk hn
  apply h
  refine Summable.of_norm_bounded_eventually_nat (hh.mul_left c⁻¹) ?_
  filter_upwards [hs.right.eventually ht] with i hi
  rw [Real.norm_of_nonneg (pooledWeight_nonneg _ _ _ _), le_inv_mul_iff₀ hc]
  exact hi _ _

theorem Pooled.estimable (h : Pooled S k) (hs : Vanishing S) (hk : 0 < k) :
    Estimable S.pooled (moment k) := by
  have : Nonempty Population := ⟨neutral⟩
  obtain ⟨t, ht, hv⟩ := panel_scores S hk
  obtain ⟨a, c, hu⟩ := estimable_accumulated (by positivity : (0 : ℝ) ≤ (1 + 2 * k) ^ k)
    ht hv (fun i => panelMean_continuous _ _ _ _) (continuous_moment k)
    (fun μ ν u v hu hv he => ⟨populationMix μ ν hu hv he,
      populationMean_mix μ ν hu hv he (power_integrable k μ) (power_integrable k ν),
      fun i => panelMean_mix _ _ _ _ μ ν hu hv he⟩)
    (fun _ _ => h.score_gap hs hk)
  exact ⟨_, hu⟩

end Rati.SLT.DiscountProbe.FreshPanel
