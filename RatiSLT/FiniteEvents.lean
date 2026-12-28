/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiniteCutoff
import RatiSLT.SpikeFinite
import RatiSLT.SpikePowers

/-! # Sharp arithmetic constants for ordinary finite-alphabet Bayes

The true prior atom and alternatives are represented in the same
parameter space. All results use the product of sampling probabilities.
-/

noncomputable section
namespace Rati.SLT.Spike
open Rati.Learning SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype X] [MeasurableSingletonClass X] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {Q : ProbDist X ℝ}
  {w₀ : Fin d → ℝ} {M : (Fin d → ℝ) → ProbDist X ℝ}
  {S : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
  {l m u v q B : ℝ}
open scoped Topology
variable {r c : ℝ}

theorem sample_ratio_ae (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S) :
    ∀ᶠ n in atTop, ∀ g : (Fin d → ℝ) → ℝ, Measurable g → (∀ w ∈ S, 0 ≤ g w) → g w₀ = 0 →
      samplePosteriorCost (Measure.dirac w₀ + μ) S g M Xs n =ᵐ[P]
        fun ω => cost μ (weightedPrior μ g) S (sampleRatio M w₀ Xs n ω) := by
  obtain ⟨_, _, _, _, _, _, _, _, hex⟩ := (iid_regular hiid h₀ hsupp hM hrfv he).basic
  have hx : ∀ᵐ ω ∂P, ∀ i, Q (Xs i ω) ≠ 0 :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae (ae_support Q)
  filter_upwards [hex, eventually_gt_atTop (0 : ℕ)] with n hn hpos
  obtain ⟨D, hD⟩ := hn
  intro g hg hg₀ hz
  have h := hD.posterior_ae hS hμ hw hg hg₀ hz
    (ae_of_all _ fun _ => by simp [sampleRatio, empiricalExcessLoss, reference_zero])
  filter_upwards [hx, h] with ω hω hω'
  exact (samplePosteriorCost_eq_gibbsCost hS h₀ hsupp hpos hω).trans hω'.symm

theorem event_weight {W : Type*} [MeasurableSpace W] (μ : Measure W) (g : W → ℝ)
    {A : Set W} (ha : MeasurableSet A) :
    weightedPrior μ (A.indicator g) = (weightedPrior μ g).restrict A := by
  have he : (fun w => ENNReal.ofReal (A.indicator g w)) =
      A.indicator (fun w => ENNReal.ofReal (g w)) := by
    ext w
    by_cases hw : w ∈ A <;> simp [hw]
  rw [weightedPrior, he, withDensity_indicator ha, weightedPrior, restrict_withDensity]
  exact ha

theorem iid_events (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (hm : HasLLCExponentsOn μ S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (hv : HasLLCOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) u v c)
    (hc : 0 < c) (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S)
    (hg : Measurable g) (hz : g w₀ = 0)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B ∧
      g w ≤ B * excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀ w ^ r)
    (hr : 0 ≤ r) (hu : u ≤ l + r) :
    let K := excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ A : Set (Fin d → ℝ), MeasurableSet A →
      |(∫ ω, samplePosteriorCost (Measure.dirac w₀ + μ) S (A.indicator g) M Xs n ω ∂P) -
        sublevelVol ((weightedPrior μ g).restrict A) S K (cutoff l n)| ≤
          E n * laplaceScale u (v + u) n := by
  have hK := measurable_excessLoss_finite Q w₀ hM
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  obtain ⟨E, hE, he'⟩ := (iid_regular hiid h₀ hsupp hM hrfv he).events hm hv hc hl hS hμ
    hK (fun w hw => (hn w hw).1) hg ((hb _ hw).1.trans (hb _ hw).2.1) hb hr hu
  refine ⟨E, hE, ?_⟩
  filter_upwards [he', sample_ratio_ae hiid h₀ hsupp hM hrfv he hS hμ hw] with n hh hs
  intro A ha
  have h := hs (A.indicator g) (hg.indicator ha) (fun w hsw => by
    by_cases hh' : w ∈ A
    · simpa only [Set.indicator_of_mem hh'] using (hb w hsw).1
    · simp [hh']) (by by_cases h : w₀ ∈ A <;> simp [h, hz])
  rw [event_weight μ g ha] at h
  rw [integral_congr_ae h]
  exact hh A

end Rati.SLT.Spike
