/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AffinityTest
import RatiSLT.ResponseMoments

/-! # A lower bound on separation from each observable moment -/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

/-- Squared Hellinger distance between the laws of one record. -/
def discrepancy (m : ℕ) (d : ℝ) (μ ν : Population) :=
  ((records m d).population μ).hellingerSq ((records m d).population ν)

theorem discrepancy_nonneg (m : ℕ) (d : ℝ) (μ ν : Population) :
    0 ≤ discrepancy m d μ ν := ProbDist.hellingerSq_nonneg _ _

theorem block_contrast (hk : 0 < k) (hm : k ≤ m) (hd : 0 < d) (μ ν : Population) :
    (scaledMoment d k μ - scaledMoment d k ν) ^ 2 * min 1 (info m d) ^ k ≤
      discrepancy m d μ ν * (4 * (1 + 2 * k) ^ k) := by
  obtain ⟨t, ht, hs⟩ := block_guarantee hk hm hd
  have he (ρ : Population) : ((records m d).population ρ).expect t = scaledMoment d k ρ := by
    rw [population, average_expect]
    simp_rw [ht]
    rfl
  have h := ProbDist.contrast_le ((records m d).population μ) ((records m d).population ν) t
  rw [he, he] at h
  have hp := info_pos (hk.trans_le hm) hd
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ min 1 (info m d) ^ k)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (discrepancy_nonneg _ _ _ _)
  linarith only [hs μ, hs ν]

theorem linked_contrast (hk : 0 < k) (hm : k ≤ m) (hd : 0 < d) (hd' : d ≤ 1)
    (μ ν : Population) :
    (linkedMoment d k μ - linkedMoment d k ν) ^ 2 ≤
      discrepancy m d μ ν * (4 * (1 + 2 * k) ^ k) := by
  refine le_trans ?_ (block_contrast hk hm hd μ ν)
  rw [linked_scaled hd.ne', linked_scaled hd.ne', ← sub_mul, mul_pow, ← pow_mul,
    mul_comm k 2, pow_mul]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (le_min
    (pow_le_one₀ hd.le hd') ?_) _) (sq_nonneg _)
  exact le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast (hk.trans_le hm))

theorem scaled_separation (h : moment k μ ≠ moment k ν) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      c ≤ |scaledMoment d k μ - scaledMoment d k ν| := by
  let c := |moment k μ - moment k ν| / 2
  have hc : 0 < c := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  have ht : Tendsto (fun d : ℝ => 2 * k * d ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).pow 2).const_mul (2 * (k : ℝ))
  refine ⟨c, hc, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with d hd hd'
  change 0 < d at hd'
  have h₁ := abs_le.mp (scaled_bias hd' k μ)
  have h₂ := abs_le.mp (scaled_bias hd' k ν)
  unfold c at *
  rcases le_total (moment k ν) (moment k μ) with hl | hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl)] at hd ⊢
    exact le_trans (by linarith) (le_abs_self _)
  rw [abs_of_nonpos (sub_nonpos.mpr hl)] at hd ⊢
  exact le_trans (by linarith) (neg_le_abs _)

end Rati.SLT.DiscountProbe.FreshPanel
