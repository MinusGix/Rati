/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikePosterior
import RatiSLT.SpikeIID
import RatiSLT.SpikeRates

/-! # The first-moment transition for a finite alphabet

The posterior uses the ordinary product of sampling probabilities.
The exponent at order one differs from the limit of the exponents
for orders below one when the weighted learning coefficient is positive.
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

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem reference_zero (M : (Fin d → ℝ) → ProbDist X ℝ) (w₀ : Fin d → ℝ) (x : X) :
    logDensityRatio (fun v => (M v).prob) w₀ x w₀ = 0 := by
  by_cases hx : M w₀ x = 0
  · simp [logDensityRatio, hx]
  simp [logDensityRatio, div_self hx]

/-- Every moment below one under the unit central condition. No volume
hypothesis on the unweighted alternatives is needed for this part. -/
theorem iid_fractional (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) ≤ 1)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) u v)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S) (hg : Measurable g)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (hz : g w₀ = 0) (hq : 0 < q) (hq' : q < 1) :
    HasLogMomentRate P (samplePosteriorCost (Measure.dirac w₀ + μ) S g M Xs)
      (fun n => laplaceScale u v n) q := by
  have hk : excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀ w₀ = 0 := by
    simp [excessLoss, reference_zero]
  have hν := weightedPrior_finite hS hμ (fun w hw => (hb w hw).2)
  rw [← weighted_add μ hg hz] at h' hν
  have ht := finite_central_moments hiid hM hrfv ((centralCondition_one_iff h₀ hsupp).mpr he)
    (exponents_add hw hk hμ) h' hS hg (fun w hw => (hb w hw).1) (finite_add _ hμ) hν
    zero_lt_one hq (by rwa [mul_one])
  simp only [one_mul, zero_sub] at ht
  refine ht.congr ?_ EventuallyEq.rfl
  filter_upwards [samplePosteriorCost_ae (μ := Measure.dirac w₀ + μ) (g := g)
    hiid hS h₀ hsupp] with n hn
  exact hn.symm

/-- The arithmetic order at the endpoint, including the extra log power. -/
theorem iid_mean (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (hl : 0 < l) (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) u v)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S) (hg : Measurable g)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (hz : g w₀ = 0) :
    (fun n => ∫ ω, samplePosteriorCost (Measure.dirac w₀ + μ) S g M Xs n ω ∂P) =Θ[atTop]
      (fun n => laplaceScale u (v + u) n) := by
  obtain ⟨C, hC, p, hp, H, hH, hF⟩ := iid_experiment hiid h₀ hsupp he hM hrfv
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  obtain ⟨a, ha, b, _, hu⟩ := posterior_bounds h h' hl hS hμ (measurable_excessLoss_finite Q w₀ hM)
    (fun w hw => (hn w hw).1) hw hg hb hz (half_pos zero_lt_one) hC hp hH.le
  refine order_of_bounds (b := b) ha ?_ ?_
  · exact (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))).mono
      fun _ hn => laplaceScale_pos hn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hu, hF,
    samplePosteriorCost_ae (μ := Measure.dirac w₀ + μ) (g := g) hiid hS h₀ hsupp] with n ht hf heq
  obtain ⟨D, hD⟩ := hf
  rw [integral_congr_ae heq]
  exact ht P _ D hD (ae_of_all _ fun ω => by
    simp [empiricalExcessLoss, reference_zero])

theorem iid_rates (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (hl : 0 < l) (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) u v)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S) (hg : Measurable g)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (hz : g w₀ = 0) :
    let Y := samplePosteriorCost (Measure.dirac w₀ + μ) S g M Xs
    Rates P Y Nat.cast u v ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasLogMomentRate P Y (fun n => laplaceScale u v n) q := by
  intro Y
  have hf (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
      HasLogMomentRate P Y (fun n => laplaceScale u v n) q :=
    iid_fractional hiid h₀ hsupp hM hrfv (fun w hw => (he w hw).le) h' hS hμ hw hg hb hz
      hq.1 hq.2
  refine ⟨⟨tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ)), ?_,
    (hf (1 / 2) ⟨by norm_num, by norm_num⟩).rate,
    iid_mean hiid h₀ hsupp hM hrfv he h hl h' hS hμ hw hg hb hz⟩, hf⟩
  exact Eventually.of_forall fun n => integral_nonneg fun ω =>
    (samplePosteriorCost_bounded hS ((hb _ hw).1.trans (hb _ hw).2) hb n ω).1

/-- Ordinary Bayes, true reference, compact region, common support.
Continuity of the sampling probabilities gives RFV automatically. -/
theorem compact_rates (hiid : IsIIDSample (M w₀).toPMF.toMeasure Xs P)
    (hsupp : ∀ w ∈ S, AbsCont (M w₀) (M w))
    (hrev : ∀ w ∈ S, AbsCont (M w) (M w₀))
    (hM : ∀ x, Continuous fun w => M w x)
    (h : HasLLCExponentsOn μ S
      (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (hl : 0 < l) (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) u v)
    (hS : IsCompact S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S) (hg : Measurable g)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (hz : g w₀ = 0) :
    let Y := samplePosteriorCost (Measure.dirac w₀ + μ) S g M Xs
    Rates P Y Nat.cast u v ∧
      ∀ q ∈ Set.Ioo (0 : ℝ) 1, HasLogMomentRate P Y (fun n => laplaceScale u v n) q := by
  have hr := ratioFloor_compact hS (fun x => (hM x).continuousOn) hsupp w₀
  exact iid_rates hiid (AbsCont.refl _) hsupp (fun x => (hM x).measurable)
    (hr.rfv (AbsCont.refl _) hsupp (centralCondition_realizable hsupp)) (ratio_one hrev)
    h hl h' hS.measurableSet hμ hw hg hb hz

end Rati.SLT.Spike
