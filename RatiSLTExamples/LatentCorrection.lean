/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LatentBounds
import RatiSLTExamples.EffectCalibration

/-! # The latent posterior on the inverse squared log scale -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {r c : ℝ} {R S : ℕ → ℝ}

open ProbeRates

def deployChance (P : Measure Ω) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (p : ℝ) :=
  P.real {ω | latentCost D Xs n ω < p}

theorem deployChance_eq (P : Measure Ω) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (p : ℝ) :
    deployChance P D Xs n p = Local.latentChance P D (fun _ i => Xs i) n p := by
  unfold deployChance Local.latentChance
  congr 1
  ext ω
  simp only [mem_ofPred_eq, latentCost, designCost, latent_square (continuous_likelihood _ _)]

theorem correction_mean (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => Real.log (scale D n) *
      (Real.log (scale D n) * (∫ ω, latentCost D Xs n ω ∂P) - 1)) atTop
        (𝓝 (-Real.eulerMascheroniConstant)) := by
  refine (Local.meanLatent_second (fair_sample hiid D) hd ht).congr fun n => ?_
  have h : (∫ ω, latentCost D Xs n ω ∂P) = Local.meanLatent P D (fun _ i => Xs i) n :=
    integral_congr_ae (ae_of_all _ fun _ => latent_square (continuous_likelihood _ _))
  rw [h]
  rfl

theorem calibrated_price (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {b : ℝ} (hb : 0 < b) (p : ℕ → ℝ) :
    Tendsto (fun n => deployChance P D Xs n (p n)) atTop (𝓝 (NormalBand.mass 0 b)) ↔
      Tendsto (fun n => Real.log (scale D n) * (Real.log (scale D n) * p n - 1)) atTop
        (𝓝 (Local.logShift b)) := by
  simp_rw [deployChance_eq]
  exact Local.latentChance_iff (fair_sample hiid D) hd ht hb

theorem price_at_mean (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    let m := fun n => ∫ ω, latentCost D Xs n ω ∂P
    Tendsto (fun n => deployChance P D Xs n (m n)) atTop
      (𝓝 (NormalBand.below Local.logShift (-Real.eulerMascheroniConstant))) ∧
    Tendsto (fun n => deployChance P D Xs n (1 / Real.log (scale D n))) atTop
      (𝓝 (NormalBand.below Local.logShift 0)) ∧
    NormalBand.below Local.logShift (-Real.eulerMascheroniConstant) ∈ Ioo (0 : ℝ) 1 ∧
    NormalBand.below Local.logShift (-Real.eulerMascheroniConstant) <
      NormalBand.below Local.logShift 0 ∧
    NormalBand.below Local.logShift 0 < 1 := by
  intro m
  have h := Local.logShift_report
  have h₁ : Local.logShift 0 < -Real.eulerMascheroniConstant := by
    rw [Local.logShift_zero]
    exact sub_lt_self _ (Real.log_pos one_lt_two)
  have h₂ := neg_neg_of_pos (one_half_pos.trans Real.one_half_lt_eulerMascheroniConstant)
  have h₃ := h₁.trans h₂
  have hh := Local.correction_curve (fair_sample hiid D) hd ht
  simp_rw [deployChance_eq, Local.chance_eq]
  refine ⟨(hh.finite_iff h₁).mpr (correction_mean hiid hd ht),
    (hh.finite_iff h₃).mpr ?_, h.interior h₁, h.strict h₁.le h₃.le h₂, (h.interior h₃).2⟩
  refine tendsto_const_nhds.congr fun n => ?_
  change 0 = Real.log (Local.time (D n)) *
    (Real.log (Local.time (D n)) * (1 / Real.log (Local.time (D n))) - 1)
  rw [mul_div_cancel₀ _ (Local.log_pos _).ne', sub_self, mul_zero]

/-- At both prices a strict majority eventually deploy, even with a discrete score. -/
theorem majority (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    ∀ᶠ n in atTop, deployChance P D Xs n (∫ ω, latentCost D Xs n ω ∂P) ∈
      Ioo (0.624754 : ℝ) 0.624755 ∧
    deployChance P D Xs n (1 / Real.log (scale D n)) ∈ Ioo (0.798662 : ℝ) 0.798663 := by
  obtain ⟨hm, hl, _⟩ := price_at_mean hiid hd ht
  exact (hm.eventually (isOpen_Ioo.mem_nhds Local.below_mean)).and
    (hl.eventually (isOpen_Ioo.mem_nhds Local.below_leading))

end Rati.SLT.DiscountProbe.Atom
