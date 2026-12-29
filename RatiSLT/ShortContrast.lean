/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchMatching
import RatiSLT.TanhTaylor

/-! # First nonzero discrepancy in short records

Match signals through degree k-1. One of the first two moments of
the observable mean differs at order k as soon as the kth signal
moments differ. The constants depend on the particular pair.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

theorem MatchBelow.contrast (h : MatchBelow k μ ν) {p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hp : HasFPowerSeriesAt (fun z => tanh z ^ j) p 0) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      |linkedMoment d j μ - linkedMoment d j ν -
        p.coeff k * (moment k μ - moment k ν) * d ^ k| ≤ C * d ^ (k+1) := by
  obtain ⟨c, hc, he⟩ := linked_taylor hp (k+1)
  refine ⟨2 * c, by positivity, ?_⟩
  filter_upwards [he] with d hd
  have h₁ := hd μ
  have h₂ := hd ν
  have hx := Finset.sum_congr (rfl : Finset.range k = _) (fun l hl =>
    congrArg (fun a => (d ^ l * p.coeff l) * a) (h l (Finset.mem_range.mp hl)))
  rw [Finset.sum_range_succ, hx, abs_le] at h₁
  rw [Finset.sum_range_succ, abs_le] at h₂
  rw [abs_le]
  constructor <;> linarith

theorem MatchBelow.short_contrast (h : MatchBelow k μ ν) (hk : 0 < k)
    (hne : moment k μ ≠ moment k ν) :
    ∃ j, 1 ≤ j ∧ j ≤ 2 ∧ ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      c * d ^ k ≤ |linkedMoment d j μ - linkedMoment d j ν| := by
  obtain ⟨j, hj, hj', p, hp, he⟩ := short_link_coefficient hk
  obtain ⟨C, hC, hC'⟩ := h.contrast hp
  let a := p.coeff k * (moment k μ - moment k ν)
  have ha : 0 < |a| / 2 := half_pos (abs_pos.mpr (mul_ne_zero he (sub_ne_zero.mpr hne)))
  refine ⟨j, hj, hj', |a| / 2, ha, ?_⟩
  filter_upwards [hC', self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos ha hC))] with d hd hd' hd''
  change 0 < d at hd'
  have hr : C * d ^ (k+1) ≤ |a| / 2 * d ^ k := by
    rw [pow_succ', ← mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_right ((lt_div_iff₀ hC).mp hd'').le (by positivity)
  let b := linkedMoment d j μ - linkedMoment d j ν
  have hb : |b - a * d ^ k| ≤ |a| / 2 * d ^ k := hd.trans hr
  have ht := abs_sub_le (a * d ^ k) b 0
  rw [sub_zero, sub_zero, abs_mul, abs_of_pos (pow_pos hd' _), abs_sub_comm _ b] at ht
  change _ ≤ |b|
  linarith

end Rati.SLT.DiscountProbe.FreshPanel
