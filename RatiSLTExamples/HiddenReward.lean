/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalRecords
import RatiSLTExamples.ThreeModels

/-! # A common set of records carries half the reward loss and one eighth of the signal loss -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

theorem three_signals (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {p x : ℝ} (hp : 0 ≤ p) (h₀ : x ∈ Icc (0 : ℝ) 1) :
    let G := fun n => eventScore D (fun _ i => Xs i) (fun _ => 1) n x
    Tendsto (fun n => massShare P (fun ω => signalMoment 1 1 p (record D Xs n ω)) (G n))
      atTop (𝓝 (x ^ ((p + 1) / 2))) := by
  intro G
  obtain ⟨h, hl⟩ := three_equal ht
  obtain ⟨X, hx, he⟩ := score_rescale (equal_odds ht) h hl (fun _ i => Xs i) x
  have hh := signal_score_law (fair_sample hiid D) hd ht h
    (Eventually.of_forall fun _ => zero_le_one) hp
  have hc : Continuous clipUnit := by unfold clipUnit; fun_prop
  have ht' : Tendsto (fun n => clipUnit (X n)) atTop (𝓝 x) := by
    simpa only [Function.comp_def, clipUnit_eq h₀] using (hc.tendsto x).comp hx
  refine ((hh.limit_iff h₀).mpr ht').congr' ?_
  filter_upwards [he] with n hn
  rw [← hn]
  rfl

theorem hidden_reward (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let G := fun n => eventScore D (fun _ i => Xs i) (fun _ => 1) n (1 / 4)
    Tendsto (fun n => massShare P (fun ω => nonnull 1 1 (record D Xs n ω)) (G n))
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n => massShare P (fun ω => signalMoment 1 1 2 (record D Xs n ω)) (G n))
      atTop (𝓝 (1 / 8)) ∧
    Tendsto (fun n => massShare P (assessment 1 D Xs n 1) (G n)) atTop (𝓝 (1 / 2)) := by
  intro G
  have hx : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have he : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have he' : (1 / 4 : ℝ) ^ (((2 : ℝ) + 1) / 2) = 1 / 8 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, he]
    norm_num
  refine ⟨?_, ?_, (eighth_to_half hiid hd ht).2⟩
  · simpa only [signalMoment_zero, zero_add, he, G] using three_signals hiid hd ht le_rfl hx
  simpa only [he', G] using three_signals hiid hd ht zero_le_two hx

theorem three_gap (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {p : ℝ} (hp : 0 < p) :
    Tendsto (signalGap P D (fun _ i => Xs i) (fun _ => 1) (fun _ => 1) p) atTop (𝓝 1) := by
  have h := (three_equal ht).1
  have hs : ∀ᶠ _ : ℕ in atTop, (0 : ℝ) ≤ 1 := Eventually.of_forall fun _ => zero_le_one
  have hw := (cutoffWidth_zero ht h).rpow_const (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hw
  have hz := full_share_one ht h hp (S := fun _ => 1)
    (by simpa only [div_one, cutoffWidth] using hw) (Eventually.of_forall fun _ => zero_lt_one)
  have hh := (signal_gap_profile (fair_sample hiid D) hd ht h hs hp).add hz
  simp only [sub_add_cancel, zero_add] at hh
  exact hh

end Rati.SLT.DiscountProbe.Atom
