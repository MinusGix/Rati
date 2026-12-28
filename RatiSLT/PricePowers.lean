/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReciprocalDecision
import RatiSLT.PriceRuns

/-! # The power scale of inverse price perturbations

For shifts of size c/t^r with r > 1/2, the decisions agree by
ordinary frequency. Below the exponent 1/2 the sign of c decides
which strict disagreement attains all subsequential frequencies.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {r q a : ℝ} {T : ℕ → ℝ}
variable {c : ℝ}

def shiftedPrice (r b c t : ℝ) := cappedPrice t (b + c / t ^ r)

theorem shifted_eventually (ht : Tendsto T atTop atTop) (hr : 0 < r) (b c : ℝ) :
    ∀ᶠ i in atTop, 0 < shiftedPrice r b c (T i) ∧
      inverseLevel (T i) (shiftedPrice r b c (T i)) = b + c / T i ^ r := by
  have hv := (((tendsto_rpow_atTop hr).comp ht).const_div_atTop c).const_add b
  have he := (tendsto_log_atTop.comp ht).atTop_add hv.neg
  filter_upwards [he.eventually (eventually_ge_atTop 1)] with i hi
  change 1 ≤ log (T i) + -(b + c / T i ^ r) at hi
  rw [← sub_eq_add_neg] at hi
  rw [shiftedPrice, capped_eq hi]
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le hi), inverse_reciprocal _ _⟩

theorem shifted_below (ht : Tendsto T atTop atTop) (hr : 0 < r) (hq : r < q)
    (b : ℝ) (hc : c < 0) : BelowPrice T q b (fun i => shiftedPrice r b c (T i)) := by
  have he := shifted_eventually ht hr b c
  refine ⟨he.mono fun _ hi => hi.1,
    (((tendsto_rpow_atTop (sub_pos.mpr hq)).comp ht).atTop_mul_const (neg_pos.mpr hc)).congr' ?_⟩
  filter_upwards [he, ht.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [Function.comp_apply, rpow_sub hp, hi.2]
  ring

theorem shifted_above (ht : Tendsto T atTop atTop) (hr : 0 < r) (hq : r < q)
    (b : ℝ) (hc : 0 < c) : AbovePrice T q b (fun i => shiftedPrice r b c (T i)) := by
  have he := shifted_eventually ht hr b c
  refine ⟨he.mono fun _ hi => hi.1,
    (((tendsto_rpow_atTop (sub_pos.mpr hq)).comp ht).atTop_mul_const hc).congr' ?_⟩
  filter_upwards [he, ht.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [Function.comp_apply, rpow_sub hp, hi.2]
  ring

theorem shifted_small (ht : Tendsto T atTop atTop) (hq : q < r) (b c : ℝ) :
    Tendsto (fun i => T i ^ q * (b + c / T i ^ r - b)) atTop (𝓝 0) := by
  refine (((tendsto_rpow_atTop (sub_pos.mpr hq)).comp ht).const_div_atTop c).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [Function.comp_apply, rpow_sub hi, div_div_eq_mul_div, add_sub_cancel_left]
  ring

namespace HarmonicPath
variable (h : H.HarmonicPath X ω)
include h

theorem shifted_match (ha : 0 < a) (hr : 1 / 2 < r) (c : ℝ) :
    Tendsto (fraction Occupation.count (fun i =>
      H.conflict X ω i ((1 + a ^ 2) / H.timePath X i ω)
        (shiftedPrice r (logShift a) c (H.timePath X i ω)))) atTop (𝓝 0) := by
  obtain ⟨q, hq, hq'⟩ := exists_between (lt_min hr (by norm_num : (1 / 2 : ℝ) < 1))
  have he := (shifted_small h.lil.grow (lt_min_iff.mp hq').1 (logShift a) c).abs
  refine h.perturbed ha ⟨hq, (lt_min_iff.mp hq').2⟩ (U := fun _ => 1 + a ^ 2)
    (V := fun i => logShift a + c / H.timePath X i ω ^ r) ?_
  filter_upwards [he.eventually (ge_mem_nhds (by simp : |(0 : ℝ)| < 1))]
    with i hi using ⟨by simp, hi⟩

theorem shifted_direct (ha : 0 < a) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (hc : c < 0) :
    AllFrequencies Occupation.count (fun i =>
      H.directLevel X ω i < 1 + a ^ 2 ∧
      shiftedPrice r (logShift a) c (H.timePath X i ω) < H.latentPath X i ω) ∧
    ∀ᶠ i in atTop, 1 + a ^ 2 ≤ H.directLevel X ω i →
      shiftedPrice r (logShift a) c (H.timePath X i ω) < H.latentPath X i ω := by
  obtain ⟨q, hq, hq'⟩ := exists_between hr.2
  have he := shifted_below h.lil.grow hr.1 hq (logShift a) hc
  exact ⟨h.toSlowPath.counts_below (harmonic_gain h.order) ha ⟨hr.1.trans hq, hq'⟩ he,
    h.toTypical.ordered_below (by linarith only [hq']) he⟩

theorem shifted_latent (ha : 0 < a) (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) (hc : 0 < c) :
    AllFrequencies Occupation.count (fun i =>
      1 + a ^ 2 < H.directLevel X ω i ∧
      H.latentPath X i ω < shiftedPrice r (logShift a) c (H.timePath X i ω)) ∧
    ∀ᶠ i in atTop, H.directLevel X ω i ≤ 1 + a ^ 2 →
      H.latentPath X i ω < shiftedPrice r (logShift a) c (H.timePath X i ω) := by
  obtain ⟨q, hq, hq'⟩ := exists_between hr.2
  have he := shifted_above h.lil.grow hr.1 hq (logShift a) hc
  exact ⟨h.toSlowPath.counts_above (harmonic_gain h.order) ha ⟨hr.1.trans hq, hq'⟩ he,
    h.toTypical.ordered_above (by linarith only [hq']) he⟩

end HarmonicPath
end Rati.SLT.DiscountProbe.ProbePlan
