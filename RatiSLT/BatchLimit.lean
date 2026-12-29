/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountableExperiments
import RatiSLT.BatchDistance
import RatiSLT.BatchNoise

/-! # Matching moments obstruct every estimator

A continuous target that distinguishes two populations agreeing
through order k-1 requires divergent effective panel size at order k.
The argument only needs separation of fixed pairs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {D : Type*} [MetricSpace D]
    {F : Population → D} {R : Rule S.Data D}

theorem separating_dilution (hf : Continuous F) (h : F μ ≠ F ν) :
    ∃ n, F (dilute n μ) ≠ F (dilute n ν) := by
  have ht₁ := (hf.tendsto μ).comp (dilute_tendsto μ)
  have ht₂ := (hf.tendsto ν).comp (dilute_tendsto ν)
  obtain ⟨n, hn⟩ := ((ht₁.dist ht₂).eventually
    (lt_mem_nhds (dist_pos.mpr h))).exists
  exact ⟨n, dist_pos.mp hn⟩

theorem panel_grows_of_separation (hc : Separates S.experiments F)
    (hf : Continuous F) (h : F μ ≠ F ν) : Tendsto S.N atTop atTop := by
  obtain ⟨n, hn⟩ := separating_dilution hf h
  have ht := hc _ _ hn
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos (share_pos n) b))] with i hi
  let P := records (S.m i) (S.d i)
  have hh : share n ≤ 1 - tvDist (P.population (dilute n μ)) (P.population (dilute n ν)) := by
    rw [← sum_min_eq_one_sub_tvDist]
    have he : ∑ a, share n * fair (S.m i) a = share n := by
      rw [← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
    rw [← he]
    exact Finset.sum_le_sum fun a _ => le_min (dilute_record _ _ _ _ a) (dilute_record _ _ _ _ a)
  by_contra! hlt
  exact hi.not_ge ((pow_le_pow_of_le_one (share_pos n).le (share_le n) hlt.le).trans
    ((pow_le_pow_left₀ (share_pos n).le hh _).trans (Panel.iid_overlap _ _ _)))

/-- Transfer the weak-record distance bound to any nonnegative
weight (a head count, or the sum of strengths of noisy reports). -/
theorem MatchBelow.effective_grows (ha : MatchBelow k μ ν) (hs : Vanishing S)
    (hm : ∀ᶠ i in atTop, 0 < S.m i) {w : ℕ → ℝ} (hwgt : ∀ i, 0 ≤ w i)
    (hp : Tendsto w atTop atTop) (ht : Tendsto (fun i =>
      w i * (fair (S.m i)).referenceDistance ((records (S.m i) (S.d i)).population μ)
        ((records (S.m i) (S.d i)).population ν)) atTop atTop) :
    Tendsto (fun i => w i * min 1 (info (S.m i) (S.d i)) ^ k) atTop atTop := by
  obtain ⟨C, hC, hb⟩ := ha.distance
  have hd : Tendsto S.d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩
  have hh := hp.atTop_mul_const (pow_pos (by norm_num : (0 : ℝ) < 1/2) k)
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hm, hd.eventually hb, ht.eventually (eventually_ge_atTop (C * b)),
    hh.eventually (eventually_ge_atTop b)] with i hi hi' hu hv
  rcases le_total (info (S.m i) (S.d i)) (1 / 2) with hw | hw
  · rw [min_eq_right (hw.trans (by norm_num))]
    have hle := hu.trans (mul_le_mul_of_nonneg_left (hi' _ hi hw) (hwgt i))
    rw [mul_left_comm] at hle
    exact le_of_mul_le_mul_left hle hC
  exact hv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (le_min (by norm_num) hw) k) (hwgt i))

theorem necessary_of_separation (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 0 < S.m i)
    (hc : Separates S.experiments F) (hf : Continuous F)
    (ha : MatchBelow k μ ν) (h : F μ ≠ F ν) : Enough S k := by
  obtain ⟨n, hn⟩ := separating_dilution hf h
  have ho := hc _ _ hn
  have ht := ProbDist.panel_necessary (N := S.N) (E := fun i => Row (S.m i))
    (R := fun i => fair (S.m i))
    (P := fun i => (records (S.m i) (S.d i)).population (dilute n μ))
    (Q := fun i => (records (S.m i) (S.d i)).population (dilute n ν))
    (fun _ => fair_pos _) (fun _ => dilute_record _ _ _ _) (fun _ => dilute_record _ _ _ _)
    (share_pos n) ho
  have hp := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (panel_grows_of_separation hc hf h)
  exact (ha.dilute_both n).effective_grows hs hm (fun _ => Nat.cast_nonneg _) hp ht

theorem panel_grows (hc : Consistent S.experiments F R)
    (hf : Continuous F) (h : F μ ≠ F ν) : Tendsto S.N atTop atTop :=
  panel_grows_of_separation hc.pairwise hf h

theorem necessary (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 0 < S.m i)
    (hc : Consistent S.experiments F R) (hf : Continuous F)
    (ha : MatchBelow k μ ν) (h : F μ ≠ F ν) : Enough S k :=
  necessary_of_separation hs hm hc.pairwise hf ha h

end Rati.SLT.DiscountProbe.FreshPanel
