/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardLorenz
import RatiSLTExamples.RareRecords

/-! # The sharp tradeoff between direct posterior mass and baseline risk -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set Local ProductModel
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design}

theorem cubic_bounds (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      let b := weightedMean P u (fun ω => slab 1 (record D Xs n ω))
      let a := weightedMean P u (baseCost 1 D Xs n)
      b ^ 3 - ε ≤ a ∧ a ≤ 1 - (1 - b) ^ 3 + ε := by
  have hh := retention_bounds (fair_sample hiid D) hd ht (equal_odds ht) le_rfl zero_le_two he
  have ht' : ((2 : ℝ) + 1) / (0 + 1) = ((3 : ℕ) : ℝ) := by norm_num
  simpa only [ht', Real.rpow_natCast, weightedMean, momentReport, directMoment_zero,
    directMoment_two, baseCost, assessment, record] using hh

/-- Rigidity of the half and eighth example, even allowing randomized rules. -/
theorem half_and_eighth_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {U : ℕ → Ω → ℝ} (hu : ∀ᶠ n in atTop, Retention (U n)) :
    let S := fun n ω => slab 1 (record D Xs n ω)
    let G := fun n => eventScore D (fun _ i => Xs i) (fun _ => 1) n (1 / 4)
    (Tendsto (fun n => weightedMean P (U n) (S n)) atTop (𝓝 (1 / 2)) ∧
     Tendsto (fun n => weightedMean P (U n) (baseCost 1 D Xs n)) atTop (𝓝 (1 / 8))) ↔
    Tendsto (fun n => weightedMean P
      (fun ω => |U n ω - (G n).indicator (fun _ => (1 : ℝ)) ω|) (S n)) atTop (𝓝 0) := by
  intro S G
  have hb : ∀ᶠ _ : ℕ in atTop, (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun _ => ⟨by norm_num, by norm_num⟩
  have hh := retention_optimal_iff (fair_sample hiid D) hd ht (equal_odds ht)
    le_rfl zero_lt_two (B := fun _ => 1 / 2) hb hu
  have h₁ : (1 / 2 : ℝ) ^ (((2 : ℝ) + 1) / (0 + 1)) = 1 / 8 := by
    rw [show ((2 : ℝ) + 1) / (0 + 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have h₂ : (1 / 2 : ℝ) ^ (((0 : ℝ) + 1) / 2)⁻¹ = 1 / 4 := by
    rw [show (((0 : ℝ) + 1) / 2)⁻¹ = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  simpa only [h₁, h₂, S, G, eventScore, belowScore, Metric.tendsto_nhds, Real.dist_eq,
    sub_zero, weightedMean, momentReport, directMoment_zero, directMoment_two,
    baseCost, assessment, record] using hh

end Rati.SLT.DiscountProbe.Atom
