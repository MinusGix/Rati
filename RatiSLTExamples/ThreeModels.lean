/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedOdds
import RatiSLTExamples.RareRecords

/-! # The same records before and after adding a latent model -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

theorem three_equal (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let V := adjustedAtom D (fun _ => 1) (fun _ => 1)
    DominantAtom D V ∧
      Tendsto (fun n => Real.log (atomSize D V n) / Real.log (atomSize D (fun _ => 1) n))
        atTop (𝓝 1) := by
  apply (equal_odds ht).adjusted (Eventually.of_forall fun _ => zero_le_one)
  simpa only [atomSize, mul_one] using log_adjustment ht

theorem three_scores (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {p x : ℝ} (hp : 0 < p) (h₀ : x ∈ Icc (0 : ℝ) 1) :
    let G := fun n => eventScore D (fun _ i => Xs i) (fun _ => 1) n x
    Tendsto (fun n => massShare P (fun ω => fullMoment 1 1 p (record D Xs n ω)) (G n))
      atTop (𝓝 (√x)) := by
  intro G
  obtain ⟨h, hl⟩ := three_equal ht
  obtain ⟨X, hx, he⟩ := score_rescale (equal_odds ht) h hl (fun _ i => Xs i) x
  have hw := (((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (h.window ht).narrows).sqrt).rpow_const (Or.inr hp.le)
  rw [Real.sqrt_zero, Real.zero_rpow hp.ne'] at hw
  have hz := full_share_one ht h hp (S := fun _ => 1)
    (by simpa only [div_one, rewardRadius] using hw)
    (Eventually.of_forall fun _ => zero_lt_one)
  have hh := full_score_limit (fair_sample hiid D) hd ht h
    (Eventually.of_forall fun _ => zero_le_one) hp hx h₀ hz
  rw [sub_self, zero_mul, one_mul, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [he] with n hn
  rw [← hn]
  rfl

theorem eighth_to_half (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let G := fun n => eventScore D (fun _ i => Xs i) (fun _ => 1) n (1 / 4)
    Tendsto (fun n => massShare P (baseCost 1 D Xs n) (G n)) atTop (𝓝 (1 / 8)) ∧
    Tendsto (fun n => massShare P (assessment 1 D Xs n 1) (G n)) atTop (𝓝 (1 / 2)) := by
  intro G
  refine ⟨(half_and_eighth hiid hd ht).2, ?_⟩
  have hh := three_scores hiid hd ht zero_lt_two
    (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
  have hs : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  simpa only [hs, fullMoment_two, massShare, assessment, G] using hh

end Rati.SLT.DiscountProbe.Atom
