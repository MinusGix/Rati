/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardTradeoff

/-! # Entropy at positive latent odds

When the latent log contribution diverges the power of the reward loss
drops out of the leading separation. The optimal budget and the leading
constant in total variation are both 1/e.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {m b : ℝ}

theorem entropy_dominant (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hp : 0 < p) (hl : Tendsto (fun n => S n * (-Real.log (cutoffWidth D V n))) atTop atTop) :
    Tendsto (fun n => entropyWeight (cutoffWidth D V n) (S n) p) atTop (𝓝 1) ∧
    Tendsto (fun n => contrastScale (cutoffWidth D V n) (S n) p *
      (-Real.log (cutoffWidth D V n))) atTop (𝓝 1) := by
  let w := cutoffWidth D V
  let L (n : ℕ) := -Real.log (w n)
  have ht' := hl.eventually (eventually_gt_atTop 0)
  have hm : Tendsto (fun n => entropyWeight (w n) (S n) p) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub ((overlap_log_zero ht h hs hp).div_atTop hl)
    rw [sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [cutoff_valid ht h hs, ht'] with n hn hi
    have ha := criticalOdds_pos hn.1.1 hp
    change 1 - overlap (w n) (S n) p * L n / (S n * L n) = _
    have hh' : S n * L n ≠ 0 := hi.ne'
    rw [overlap, entropyWeight, div_mul_eq_mul_div, mul_assoc, div_right_comm,
      mul_div_cancel_right₀ _ hh', one_sub_div (by positivity), add_sub_cancel_left]
  refine ⟨hm, ?_⟩
  have ho := hm.add (overlap_zero ht h hs hp)
  rw [add_zero] at ho
  have hv := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_atTop_add_const_left _ 1 hl))
  rw [sub_zero] at hv
  have hh := hv.div ho one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [cutoff_valid ht h hs, hs, ht'] with n hn hi hz
  have hB : 0 < signalBoost (w n) (S n) := hn.2.2
  have hc : 0 < contrastScale (w n) (S n) p := contrastScale_pos hn.1 hi hp
  change (1 - 1 / signalBoost (w n) (S n)) /
    (entropyWeight (w n) (S n) p + overlap (w n) (S n) p) =
      contrastScale (w n) (S n) p * L n
  rw [← nonnull_ratio hn.1 hi hp, one_sub_div hB.ne']
  have he : signalBoost (w n) (S n) - 1 = S n * L n := add_sub_cancel_left _ _
  have hs' : S n ≠ 0 := left_ne_zero_of_mul hz.ne'
  rw [he]
  change S n * L n / signalBoost (w n) (S n) /
    (S n / signalBoost (w n) (S n) / contrastScale (w n) (S n) p) = _
  field_simp

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem gain_tv_limit (hp : 0 < p) (hm : m ∈ Icc (0 : ℝ) 1)
    (hl : Tendsto (gainWeight D R S p) atTop (𝓝 m)) :
    Tendsto (fun n => reportTV P (signalReport D Y R S 0 n) (fullReport D Y R S p n) /
      gainScale D R S p n) atTop (𝓝 (bestGain (gainCurve p m))) := by
  have hg := reward_tradeoff hx hd ht h hs hp
  have hh := hg.family.continuous_bestGain m hm |>.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hl, hg.parameter⟩)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hg.tv.add hh

theorem gain_rule_limit (hp : 0 < p) (hb : b ∈ Icc (0 : ℝ) 1)
    (hl : Tendsto (gainWeight D R S p) atTop (𝓝 m)) :
    Tendsto (fun n => scaledGain P (signalReport D Y R S 0 n) (fullReport D Y R S p n)
      (gainScale D R S p n) (gainCut D Y R S n b)) atTop (𝓝 (gainCurve p m b)) := by
  have hg := reward_tradeoff hx hd ht h hs hp
  have hh := (hg.family.continuous.tendsto (m, b)).comp (hl.prodMk_nhds tendsto_const_nhds)
  have ht' := hg.threshold (B := fun _ => b) (Eventually.of_forall fun _ => hb)
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using ht'.2.add hh

theorem entropy_tv (hp : 0 < p)
    (hl : Tendsto (fun n => S n * (-Real.log (cutoffWidth D (adjustedAtom D R S) n)))
      atTop atTop) :
    Tendsto (fun n => (-Real.log (cutoffWidth D (adjustedAtom D R S) n)) *
      reportTV P (signalReport D Y R S 0 n) (fullReport D Y R S p n))
      atTop (𝓝 (Real.exp (-1))) := by
  obtain ⟨hm, hv⟩ := entropy_dominant ht h hs hp hl
  have hh := (gain_tv_limit hx hd ht h hs hp (right_mem_Icc.mpr zero_le_one) hm).mul hv
  rw [bestGain_entropy hp, mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [(reward_tradeoff hx hd ht h hs hp).pos] with n hn
  change _ / gainScale D R S p n * (gainScale D R S p n * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ hn.ne', mul_comm]

theorem entropy_rule (hp : 0 < p) (hb : b ∈ Icc (0 : ℝ) 1)
    (hl : Tendsto (fun n => S n * (-Real.log (cutoffWidth D (adjustedAtom D R S) n)))
      atTop atTop) :
    Tendsto (fun n => (-Real.log (cutoffWidth D (adjustedAtom D R S) n)) *
      (weightedMean P (gainCut D Y R S n b) (signalReport D Y R S 0 n) -
        weightedMean P (gainCut D Y R S n b) (fullReport D Y R S p n)))
      atTop (𝓝 (Real.negMulLog b)) := by
  obtain ⟨hm, hv⟩ := entropy_dominant ht h hs hp hl
  have hh := (gain_rule_limit hx hd ht h hs hp hb hm).mul hv
  rw [gainCurve_one, mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [(reward_tradeoff hx hd ht h hs hp).pos] with n hn
  change _ / gainScale D R S p n * (gainScale D R S p n * _) = _
  rw [← mul_assoc, div_mul_cancel₀ _ hn.ne', mul_comm]

end Rati.SLT.DiscountProbe.Local
