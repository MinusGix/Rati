/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CompactCounts

/-!
# Distinguishing parameters from their expected count profiles

The coordinates (x, xb) identify the active part of the model and
collapse the zero signal. The two contrasts separate these coordinates
uniformly up to the critical speed. Each faster parameter has limiting
profile zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.CompactSpeed

open Rati.Learning BinaryRegression SpeedBand Set Filter
open scoped Topology

def feature (p : ℝ × ℝ) := (p.1, p.1 * p.2)

theorem continuous_feature : Continuous feature :=
  continuous_fst.prodMk (continuous_fst.mul continuous_snd)

variable {n : ℕ} {p q w v : ℝ × ℝ}

theorem feature_eq_iff : feature (reduce w) = feature (reduce v) ↔ reduce w = reduce v := by
  refine ⟨fun he => ?_, congrArg _⟩
  have hx := congrArg Prod.fst he
  change (reduce w).1 = (reduce v).1 at hx
  by_cases h : (reduce w).1 = 0
  · have h₁ := finite_iff.mpr h
    have h₂ := finite_iff.mpr (hx.symm.trans h)
    simp only [reduce, ite_eq_left h₁, ite_eq_left h₂]
  have hb : (reduce w).1 * (reduce w).2 = (reduce v).1 * (reduce v).2 := congrArg Prod.snd he
  rw [← hx] at hb
  exact Prod.ext hx (mul_left_cancel₀ h hb)

private theorem ordered_product (hq : q ∈ domain) (ho : |p.1| ≤ |q.1|) :
    |p.1 * p.2 - q.1 * q.2| ≤ |p.1 - q.1| + speedDistance p q := by
  have hs : |q.2| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  rw [speedDistance, min_eq_left ho, abs_sub_comm q.2 p.2]
  have ht := abs_sub_le (p.1 * p.2) (p.1 * q.2) (q.1 * q.2)
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul] at ht
  linarith only [ht, mul_le_of_le_one_right (abs_nonneg (p.1 - q.1)) hs]

theorem feature_gap (hl : 4 ≤ logSize n) (hp : p ∈ domain) (hq : q ∈ domain) :
    dist (feature p) (feature q) ≤ 2 * jointGap n p q := by
  have he : |p.1 * p.2 - q.1 * q.2| ≤ |p.1 - q.1| + speedDistance p q := by
    rcases le_total |p.1| |q.1| with ho | ho
    · exact ordered_product hq ho
    rw [abs_sub_comm, abs_sub_comm p.1, speedDistance_symm]
    exact ordered_product hp ho
  have ht : speedDistance p q ≤ jointGap n p q := by
    have hs : 0 ≤ speedDistance p q := by unfold speedDistance; positivity
    exact (le_mul_of_one_le_left hs (by linarith : 1 ≤ logSize n)).trans (le_max_right _ _)
  have hx : |p.1 - q.1| ≤ jointGap n p q := le_max_left _ _
  simp only [Prod.dist_eq, feature, Real.dist_eq]
  exact max_le (by linarith only [hx, jointGap_nonneg n p q]) (by linarith only [ht, he, hx])

theorem predict_encode (p : ℝ × ℝ) (n : ℕ) (j : Bool) :
    predicted n (encodePair p) j = drift (predictor n p) (weights n j) / slope n := by
  rw [predicted, logits_encode]
  rfl

theorem active_gap (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hp : p ∈ domain) (hq : q ∈ domain) :
    dist (feature p) (feature q) ≤
      8 * dist (predicted n (encodePair p)) (predicted n (encodePair q)) := by
  obtain ⟨j,hj⟩ := joint_separation hn hl hp hq
  have ht := dist_le_pi_dist (predicted n (encodePair p)) (predicted n (encodePair q)) j
  rw [predict_encode, predict_encode, Real.dist_eq, ← sub_div, abs_div,
    abs_of_pos (slope_pos hl), div_le_iff₀ (slope_pos hl)] at ht
  have hu : jointGap n p q ≤ 4 * dist (predicted n (encodePair p))
      (predicted n (encodePair q)) := by
    apply (mul_le_mul_iff_right₀ (slope_pos hl)).mp
    linarith only [hj,ht]
  linarith only [feature_gap hl hp hq, hu]

theorem finite_profile (hw : w ∈ space) (hf : finite w) :
    Tendsto (fun n => predicted n w) atTop (𝓝 0) := by
  have hs := finite_summable hw hf
  let B := ∑' i, logits w i ^ 2
  have hb : 0 ≤ B := tsum_nonneg fun _ => sq_nonneg _
  have ht : Tendsto (fun n => countBound n * B) atTop (𝓝 0) := by
    simpa using countBound_zero.mul_const B
  refine tendsto_pi_nhds.mpr fun j => ?_
  have he : Tendsto (fun n => predicted n w j ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [logSize_atTop.eventually (eventually_ge_atTop 4)] with n hn
    have hi : strength (fun i : Fin n => logits w i) ≤ B := by
      rw [strength, Fin.sum_univ_eq_sum_range (fun i => logits w i ^ 2)]
      exact hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    have hg : strength (weights n j) ≤ 2 * ((∑ i, strength (weights n i)) + 2) := by
      have hh : strength (weights n j) ≤ ∑ i, strength (weights n i) :=
        Finset.single_le_sum (f := fun i => strength (weights n i))
          (fun _ _ => strength_nonneg _) (Finset.mem_univ j)
      linarith only [hh, strength_nonneg (weights n j)]
    rw [predicted, div_pow]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_ratio hn) hb)
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ((drift_sq _ _).trans ?_) (sq_nonneg _)
    exact mul_le_mul hg hi (strength_nonneg _) ((strength_nonneg _).trans hg)
  change Tendsto (fun n => predicted n w j) atTop (𝓝 0)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Function.comp_def] using he.sqrt

theorem reduced_profile (hw : w ∈ space) :
    Tendsto (fun n => dist (predicted n (encodePair (reduce w))) (predicted n w))
      atTop (𝓝 0) := by
  by_cases h : finite w
  · have he : encodePair (reduce w) ∈ space := by
      rw [reduce, ite_eq_left h]
      exact encode_mem (by norm_num [admissiblePair])
    have hf : finite (encodePair (reduce w)) := Or.inl (finite_iff.mp h)
    simpa only [dist_self] using (finite_profile he hf).dist (finite_profile hw h)
  simp [active_eq h]

theorem profiles_apart (hw : w ∈ space) (hv : v ∈ space) (h : v ∉ compatible w) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ε ≤ dist (predicted n w) (predicted n v) := by
  let d := dist (feature (reduce w)) (feature (reduce v))
  have hd : 0 < d := dist_pos.mpr (fun he => h ⟨hv, (feature_eq_iff.mp he).symm⟩)
  have ht : 0 < d / 32 := by positivity
  refine ⟨d / 32, ht, ?_⟩
  filter_upwards [eventually_ge_atTop 1, logSize_atTop.eventually (eventually_ge_atTop 4),
    (reduced_profile hw).eventually (gt_mem_nhds ht),
    (reduced_profile hv).eventually (gt_mem_nhds ht)] with n hn hl h₁ h₂
  have hg := active_gap hn hl (decode_mem hw) (decode_mem hv)
  have he := dist_triangle (predicted n (encodePair (reduce w))) (predicted n w)
    (predicted n (encodePair (reduce v)))
  have hu := dist_triangle_right (predicted n w) (predicted n (encodePair (reduce v)))
    (predicted n v)
  unfold d at *
  linarith only [hd,h₁,h₂,hg,he,hu]

end Rati.SLT.DiscountProbe.Ages.CompactSpeed
