/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiniteEvents

/-! # Exact risk constants at an ordinary Bayesian atom -/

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
variable {c r : ℝ}

/-- Sharp arithmetic asymptotic with possibly different ordinary
and decision-weighted learning coefficients. -/
theorem iid_leading (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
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
    Tendsto (fun n => (∫ ω, samplePosteriorCost (Measure.dirac w₀ + μ) S g M Xs n ω ∂P) /
      laplaceScale u (v + u) n) atTop (𝓝 (c * l ^ u)) := by
  have hK := measurable_excessLoss_finite Q w₀ hM
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  have hh := (iid_regular hiid h₀ hsupp hM hrfv he).leading hm hv hc hl hS hμ hK
    (fun w hw => (hn w hw).1) hg ((hb _ hw).1.trans (hb _ hw).2.1) hb hr hu
  refine hh.congr' ?_
  filter_upwards [sample_ratio_ae hiid h₀ hsupp hM hrfv he hS hμ hw] with n hs
  rw [integral_congr_ae (hs g hg (fun w hw => (hb w hw).1) hz)]

/-- With a positive power of population excess loss as deployment cost,
the original volume law suffices. -/
theorem iid_power (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (he : ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) = 1)
    (hm : HasLLCOn μ S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m c)
    (hc : 0 < c) (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S)
    (hr : 0 < r) :
    let K := excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀
    Tendsto (fun n => (∫ ω, samplePosteriorCost (Measure.dirac w₀ + μ) S
      (fun w => K w ^ r) M Xs n ω ∂P) / laplaceScale (l + r) (m + (l + r)) n)
      atTop (𝓝 (c * (l / (l + r)) * l ^ (l + r))) := by
  intro K
  have hK : Measurable K := measurable_excessLoss_finite Q w₀ hM
  obtain ⟨B, _, hn⟩ := rfv_loss_bounds hrfv
  have hh := (iid_regular hiid h₀ hsupp hM hrfv he).power hm hc hl hS hμ hK
    (fun w hw => (hn w hw).1) (fun w hw => (hn w hw).2) hr.le
  refine hh.congr' ?_
  filter_upwards [sample_ratio_ae hiid h₀ hsupp hM hrfv he hS hμ hw] with n hs
  have hz : K w₀ = 0 := by simp [K, excessLoss, reference_zero]
  rw [integral_congr_ae (hs (fun w => K w ^ r) (hK.pow_const r) (fun w hw =>
    Real.rpow_nonneg (hn w hw).1 _) (by rw [hz, Real.zero_rpow hr.ne']))]

/-- With the truth in the model, compactness, continuity and common
support discharge the moment and normalization hypotheses. -/
theorem compact_leading (hiid : IsIIDSample (M w₀).toPMF.toMeasure Xs P)
    (hsupp : ∀ w ∈ S, AbsCont (M w₀) (M w)) (hrev : ∀ w ∈ S, AbsCont (M w) (M w₀))
    (hM : ∀ x, Continuous fun w => M w x)
    (hm : HasLLCExponentsOn μ S (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (hv : HasLLCOn (weightedPrior μ g) S
      (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) u v c)
    (hc : 0 < c) (hl : 0 < l) (hS : IsCompact S) (hμ : μ S ≠ ⊤) (hw : w₀ ∈ S)
    (hg : Measurable g) (hz : g w₀ = 0)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B ∧
      g w ≤ B * excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀ w ^ r)
    (hr : 0 ≤ r) (hu : u ≤ l + r) :
    Tendsto (fun n => (∫ ω, samplePosteriorCost (Measure.dirac w₀ + μ) S g M Xs n ω ∂P) /
      laplaceScale u (v + u) n) atTop (𝓝 (c * l ^ u)) := by
  have h := ratioFloor_compact hS (fun x => (hM x).continuousOn) hsupp w₀
  exact iid_leading hiid (AbsCont.refl _) hsupp (fun x => (hM x).measurable)
    (h.rfv (AbsCont.refl _) hsupp (centralCondition_realizable hsupp)) (ratio_one hrev)
    hm hv hc hl hS.measurableSet hμ hw hg hz hb hr hu

end Rati.SLT.Spike
