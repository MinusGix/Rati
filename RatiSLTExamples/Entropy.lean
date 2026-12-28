/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EntropyLimit
import RatiSLTExamples.ThreeModels

/-! # Equal model odds give the same logarithmic distance for all powers

The score threshold retains a fraction 1/e of non-null posterior
mass on average. Under reward weighting it retains less by about
2/(e log t), which exhausts the total variation to first order.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {p b : ℝ}

theorem three_cutoff_log (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let V := adjustedAtom D (fun _ => 1) (fun _ => 1)
    Tendsto (fun n => -Real.log (cutoffWidth D V n) / Real.log (time (D n))) atTop
      (𝓝 (1 / 2)) := by
  intro V
  obtain ⟨h, hv⟩ := three_equal ht
  have hl := Real.tendsto_log_atTop.comp (time_top (n := id) ht)
  have hh : Tendsto (fun n => Real.log (atomSize D V n) / Real.log (time (D n)))
      atTop (𝓝 (1 / 2)) := by
    simpa only [atomSize, mul_one, root, Real.log_sqrt (time_pos _).le, div_div_eq_mul_div,
      mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), div_right_comm] using hv.div_const 2
  have hg : Tendsto (Real.log ∘ atomSize D V) atTop atTop := Real.tendsto_log_atTop.comp h.grows
  have h₁ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hg).mul hh
  have h₂ := (tendsto_const_nhds (x := Real.log 2)).div_atTop hl
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).sub (h₂.add h₁)).div_const 2
  rw [zero_mul, zero_add, sub_zero] at he
  refine he.congr' ?_
  filter_upwards [(h.window ht).basic, hg.eventually (eventually_gt_atTop 0),
    hl.eventually (eventually_gt_atTop 0)] with n hn hu hc
  have hj : 0 < atomPrecision D V n := zero_lt_one.trans hn.2.1
  change 0 < Real.log (atomSize D V n) at hu
  change 0 < Real.log (time (D n)) at hc
  simp only [Function.comp_apply, id_eq]
  rw [cutoffWidth, rewardRadius,
    Real.log_sqrt (show 0 ≤ 2 / atomPrecision D V n by positivity),
    Real.log_div two_ne_zero hj.ne', atomPrecision, Real.log_div (time_pos _).ne' hu.ne']
  field_simp
  ring

private theorem time_mul {a : ℕ → ℝ} {x : ℝ}
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (ha : Tendsto (fun n =>
      -Real.log (cutoffWidth D (adjustedAtom D (fun _ => 1) (fun _ => 1)) n) * a n)
        atTop (𝓝 x)) :
    Tendsto (fun n => Real.log (time (D n)) * a n) atTop (𝓝 (2 * x)) := by
  have hh := ha.div (three_cutoff_log ht) (by norm_num)
  rw [show x / (1 / 2) = 2 * x by ring] at hh
  refine hh.congr' ?_
  filter_upwards [(cutoff_log ht (three_equal ht).1).eventually (eventually_gt_atTop 0)]
    with n hn
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div, mul_assoc, mul_div_cancel_left₀ _ hn.ne', mul_comm]

theorem three_entropy_tv (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let B := signalReport D Y E E 0
    let A := fullReport D Y E E p
    Tendsto (fun n => Real.log (time (D n)) * reportTV P (B n) (A n)) atTop
      (𝓝 (2 * Real.exp (-1))) := by
  intro Y E B A
  apply time_mul ht
  exact entropy_tv (fair_sample hiid D) hd ht (three_equal ht).1
    (Eventually.of_forall fun _ => zero_le_one) hp
    (by simpa only [one_mul] using cutoff_log ht (three_equal ht).1)

theorem three_entropy_rule (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hp : 0 < p) (hb : b ∈ Icc (0 : ℝ) 1) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let E := fun _ : ℕ => (1 : ℝ)
    let B := signalReport D Y E E 0
    let A := fullReport D Y E E p
    let U := fun n => gainCut D Y E E n b
    Tendsto (fun n => weightedMean P (U n) (B n)) atTop (𝓝 b) ∧
    Tendsto (fun n => Real.log (time (D n)) *
      (weightedMean P (U n) (B n) - weightedMean P (U n) (A n))) atTop
      (𝓝 (2 * Real.negMulLog b)) := by
  intro Y E B A U
  have hs : ∀ᶠ n in atTop, 0 ≤ E n := Eventually.of_forall fun _ => zero_le_one
  constructor
  · have hh := (reward_tradeoff (fair_sample hiid D) hd ht (three_equal ht).1 hs hp).threshold
      (B := fun _ => b) (Eventually.of_forall fun _ => hb)
    simpa only [sub_add_cancel, zero_add] using hh.1.add_const b
  apply time_mul ht
  exact entropy_rule (fair_sample hiid D) hd ht (three_equal ht).1 hs hp hb
    (by simpa only [one_mul] using cutoff_log ht (three_equal ht).1)

end Rati.SLT.DiscountProbe.Atom
