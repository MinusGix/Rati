/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalTV
import RatiSLTExamples.HiddenReward

/-! # Equal prior weights and squared loss

The score cutoff at one third is asymptotically optimal for separating
the signal from reward. No other event improves its limiting difference.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

theorem powerTV_three : powerTV 3 = 2 / (3 * √3) := by
  have he : separatingShare 3 = 1 / √3 := by
    rw [separatingShare, show ((3 : ℝ) - 1)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_inv, one_div]
  have hh := separatingShare_eq (k := 3) (by norm_num)
  rw [powerTV, show 2 / (3 * √3) = 2 / 3 * (1 / √3) by ring, ← he]
  linarith only [hh]

theorem three_variations (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let Y := fun (n : ℕ) (i : Fin n) => Xs i
    let B := signalReport D Y (fun _ => 1) (fun _ => 1) 0
    let A := fullReport D Y (fun _ => 1) (fun _ => 1) 2
    let G := signalReport D Y (fun _ => 1) (fun _ => 1) 2
    Tendsto (fun n => reportTV P (B n) (A n)) atTop (𝓝 0) ∧
    Tendsto (fun n => reportTV P (A n) (G n)) atTop (𝓝 (2 / (3 * √3))) := by
  have hz := three_gap hiid hd ht zero_lt_two
  obtain ⟨_, ha, hg⟩ := record_variations (fair_sample hiid D) hd ht (three_equal ht).1
    (Eventually.of_forall fun _ => zero_le_one) zero_lt_two
  have hh := ha.add ((tendsto_const_nhds (x := (1 : ℝ)) |>.sub hz).mul_const (powerTV (2 + 1)))
  have hv := hg.add (hz.mul_const (powerTV (2 + 1)))
  simp only [sub_add_cancel, sub_self, zero_mul, zero_add, one_mul,
    show (2 : ℝ) + 1 = 3 by norm_num, powerTV_three] at hh hv
  exact And.intro hh hv

theorem third_separation (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let G := fun n => eventScore D (fun _ i => Xs i) (fun _ => 1) n (1 / 3)
    Tendsto (fun n => massShare P (assessment 1 D Xs n 1) (G n) -
      massShare P (fun ω => signalMoment 1 1 2 (record D Xs n ω)) (G n))
      atTop (𝓝 (2 / (3 * √3))) := by
  have hx : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have he : √(1 / 3 : ℝ) - (1 / 3 : ℝ) ^ (((2 : ℝ) + 1) / 2) = 2 / (3 * √3) := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num), Real.sqrt_one]
    ring
  have hh := (three_scores hiid hd ht zero_lt_two hx).sub (three_signals hiid hd ht zero_le_two hx)
  simpa only [he, fullMoment_two, massShare, assessment] using hh

end Rati.SLT.DiscountProbe.Atom
