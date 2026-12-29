/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BlockContrast
import RatiSLT.ShortContrast

/-! # Testing fixed populations from two or more actions per person

The first moment order on which the populations differ controls a
test for this pair. The record length can fall below this order.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}

private theorem short_info (hm : m ≤ k) (hd : 0 < d) :
    min 1 (info m d) ^ k ≤ (k : ℝ) ^ k * (d ^ k) ^ 2 := by
  have hi : 0 ≤ info m d := by unfold info; positivity
  rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (le_min zero_le_one hi) ((min_le_right _ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _))) _

/-- A uniform-in-length bound for a particular pair. Long records
use blocks of order k. Short records use only the first two
observable moments and a pair-dependent Taylor coefficient. -/
theorem MatchBelow.discrepancy_lower (h : MatchBelow k μ ν)
    (hk : 0 < k) (he : moment k μ ≠ moment k ν) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ m ≥ 2,
      c * min 1 (info m d) ^ k ≤ discrepancy m d μ ν := by
  obtain ⟨a, ha, ha'⟩ := scaled_separation he
  obtain ⟨j, hj, hj', b, hb, hb'⟩ := h.short_contrast hk he
  let C (l : ℕ) := 4 * (1 + 2 * (l : ℝ)) ^ l
  have hp (l : ℕ) : 0 < C l := by unfold C; positivity
  let u := a ^ 2 / C k
  let v := b ^ 2 / (C j * (k : ℝ) ^ k)
  have hu : 0 < u := div_pos (by positivity) (hp _)
  have hv : 0 < v := div_pos (by positivity) (mul_pos (hp _) (by positivity))
  refine ⟨min u v, lt_min hu hv, ?_⟩
  filter_upwards [ha', hb', self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one' ℝ))] with d h₁ h₂ hd hd' m hm
  change 0 < d at hd
  have hi := info_pos (by omega : 0 < m) hd
  have hB : 0 ≤ min 1 (info m d) ^ k := by positivity
  rcases le_total k m with hkm | hkm
  · refine (mul_le_mul_of_nonneg_right (min_le_left u v) hB).trans ?_
    unfold u
    rw [div_mul_eq_mul_div, div_le_iff₀ (hp k)]
    have ha'' := sq_le_sq.mpr (show |a| ≤ _ from (abs_of_pos ha).trans_le h₁)
    exact (mul_le_mul_of_nonneg_right ha'' hB).trans (block_contrast hk hkm hd μ ν)
  refine (mul_le_mul_of_nonneg_right (min_le_right u v) hB).trans
    ((mul_le_mul_of_nonneg_left (short_info hkm hd) hv.le).trans ?_)
  have ht := linked_contrast hj (hj'.trans hm) hd (le_of_lt hd') μ ν
  have hh := (sq_le_sq.mpr (show |b * d ^ k| ≤ _ from
    (abs_of_pos (mul_pos hb (pow_pos hd _))).trans_le h₂)).trans ht
  rw [mul_pow] at hh
  unfold v
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos (hp j) (by positivity : 0 < (k : ℝ) ^ k)),
    ← mul_assoc _ (C j)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (k : ℝ) ^ k))
  ring_nf
  exact le_rfl

def Separated (S : Schedule) (μ ν : Population) : Prop :=
  Tendsto (fun i => 1 - tvDist (S.experiments i μ) (S.experiments i ν)) atTop (𝓝 0)

theorem MatchBelow.separated (h : MatchBelow k μ ν)
    (hk : 0 < k) (he : moment k μ ≠ moment k ν) (hs : Vanishing S)
    (hm : ∀ᶠ i in atTop, 2 ≤ S.m i) (hN : Enough S k) : Separated S μ ν := by
  obtain ⟨c, hc, ht⟩ := h.discrepancy_lower hk he
  have hd : Tendsto S.d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩
  apply ProbDist.panel_sufficient
    (P := fun i => (records (S.m i) (S.d i)).population μ)
    (Q := fun i => (records (S.m i) (S.d i)).population ν) (N := S.N)
  refine tendsto_atTop_mono' _ ?_ (hN.const_mul_atTop hc)
  filter_upwards [hd.eventually ht, hm] with i hi hm'
  rw [effective, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hi _ hm') (by positivity)

end Rati.SLT.DiscountProbe.FreshPanel
