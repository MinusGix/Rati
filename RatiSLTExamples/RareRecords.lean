/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RareRecords
import RatiSLTExamples.MovingOdds

/-! # Rare records accounting for posterior cost at zero reward -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

theorem equal_odds (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    DominantAtom D (fun _ => 1) := by
  have hu : Tendsto (atomSize D fun _ => 1) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp (time_top (n := id) ht)).congr fun n =>
      (mul_one (root (D n))).symm
  exact (SubexponentialCap.const ht zero_le_one).dominant ht
    (Eventually.of_forall fun _ => le_add_of_nonneg_left zero_le_one) hu

/-- In the same experiment as opposite_limits, keep just the records
with squared score above the square root of log(√t). -/
theorem rare_baseline (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let G := fun n => {ω | √(Real.log (√(scale D n))) <
      tilt (D n) (fun i => Xs i ω) ^ 2}
    Tendsto (fun n => P.real (G n)) atTop (𝓝 0) ∧
      Tendsto (fun n => massShare P (baseCost 1 D Xs n) (G n)) atTop (𝓝 1) := by
  intro G
  obtain ⟨h₁, h₂⟩ := rare_full (fair_sample hiid D) hd ht (equal_odds ht)
  have hh := h₂ 2 zero_le_two
  simpa only [atomSize, mul_one, root, scoreTail, statistic, G, massShare, momentReport,
    directMoment_two, baseCost, assessment, record, scale, time] using And.intro h₁ hh

theorem half_and_eighth (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let G := fun n => eventScore D (fun _ i => Xs i) (fun _ => 1) n (1 / 4)
    Tendsto (fun n => massShare P (fun ω => slab 1 (record D Xs n ω)) (G n))
      atTop (𝓝 (1 / 2)) ∧
    Tendsto (fun n => massShare P (baseCost 1 D Xs n) (G n)) atTop (𝓝 (1 / 8)) := by
  intro G
  have hx : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
  have h₁ := score_shape (fair_sample hiid D) hd ht (equal_odds ht) le_rfl hx
  have h₂ := score_shape (fair_sample hiid D) hd ht (equal_odds ht) zero_le_two hx
  have he : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  have he' : (1 / 4 : ℝ) ^ (((2 : ℝ) + 1) / 2) = 1 / 8 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, he]
    norm_num
  simpa only [massShare, momentReport, directMoment_zero, directMoment_two, zero_add, G, he', he,
    baseCost, assessment, record] using And.intro h₁ h₂

end Rati.SLT.DiscountProbe.Atom
