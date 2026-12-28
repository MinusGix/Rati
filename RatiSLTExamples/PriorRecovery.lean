/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorRecovery
import RatiSLTExamples.EffectCalibration

/-! # Reading the relative prior odds from two sampling averages -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {r c : ℝ} {R S : ℕ → ℝ}

theorem prior_recovery (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hc : 0 < c) :
    let I := fun n => ∫ ω, effect (R n) D Xs n (S n) ω ∂P
    let J := fun n => meanEffect P (R n) D Xs n (S n)
    let W := fun n => Real.sqrt (scale D n) * R n
    let Q := fun n => scale D n * S n
    (∀ a ≥ 0, (Tendsto I atTop (𝓝 (Local.gaussianEffect c)) ∧
      Tendsto J atTop (𝓝 (c / (2 * Local.normalSelected a + c)))) ↔
      (Tendsto Q atTop (𝓝 c) ∧ Tendsto W atTop (𝓝 a))) ∧
    ((Tendsto I atTop (𝓝 (Local.gaussianEffect c)) ∧ Tendsto J atTop (𝓝 0)) ↔
      (Tendsto Q atTop (𝓝 c) ∧ Tendsto W atTop atTop)) :=
  Local.prior_recovery (fair_sample hiid D) hd ht hr hs hc

theorem separation (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {b B : ℝ} (hb : 0 < b) (hB : b ≤ B) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ r ≥ 0, ∀ ρ ≥ 0, scale D n * ρ ∈ Icc b B →
      meanEffect P r D Xs n ρ + δ < ∫ ω, effect r D Xs n ρ ω ∂P :=
  Local.separation (fair_sample hiid D) hd ht hb hB

/-- When the latent odds have a critical scale, this particular mean
effect identifies whether the prior atom has negligible weight. -/
theorem negligible_null (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => scale D n * S n) atTop (𝓝 c)) :
    Tendsto (fun n => meanEffect P (R n) D Xs n (S n)) atTop (𝓝 (c / (4 + c))) ↔
      Tendsto (fun n => Real.sqrt (scale D n) * R n) atTop (𝓝 0) := by
  have hu := (Local.arithmetic_calibration (fair_sample hiid D) hd ht hr hs hc he).1 0 le_rfl
  rw [Local.normalSelected_zero, show (2 : ℝ) * 2 = 4 by norm_num] at hu
  exact hu

end Rati.SLT.DiscountProbe.Atom
