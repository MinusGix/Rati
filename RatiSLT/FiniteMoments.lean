/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EmpiricalLoss

/-! # Moments of posterior costs for IID finite observations

The moment radius is common to all decisions and priors. RFV and the
sampling law determine it before imposing any volume hypotheses.
A sufficiently small inverse temperature gives the arithmetic mean
rate directly. At the ordinary temperature we always get an interval
of positive and inverse moments as well as the expected log.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Filter Asymptotics SingularLearningTheory Rati.Learning
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype X] [MeasurableSingletonClass X] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {Q : ProbDist X ℝ}
  {w₀ : Fin d → ℝ} {M : (Fin d → ℝ) → ProbDist X ℝ}
  {S : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
  {l m l' m' : ℝ}

omit [IsProbabilityMeasure P] in
theorem samplePosteriorCost_ae (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (hS : MeasurableSet S) (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w)) :
    ∀ᶠ n in atTop, samplePosteriorCost μ S g M Xs n =ᵐ[P]
      fun ω => gibbsCost μ S g (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω) n := by
  have hx : ∀ᵐ ω ∂P, ∀ i, Q (Xs i ω) ≠ 0 :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae (ae_support Q)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact hx.mono fun _ hω => samplePosteriorCost_eq_gibbsCost hS h₀ hsupp hn hω

/-- For every temperature β and log moment q with q β below one
model-dependent threshold. All priors and costs can use the same threshold. -/
theorem finite_cost_moments
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S) :
    ∃ t > (0 : ℝ), ∀ {μ : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ} {l m l' m' β q : ℝ},
      HasLLCExponentsOn μ S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m →
      HasLLCExponentsOn (weightedPrior μ g) S
        (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l' m' →
      MeasurableSet S → Measurable g → (∀ w ∈ S, 0 ≤ g w) →
      μ S ≠ ⊤ → weightedPrior μ g S ≠ ⊤ → 0 < β → 0 < q → q * β < t →
      HasLogMomentRate P (fun n ω => gibbsCost μ S g
        (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω) (β * n))
        (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) q := by
  obtain ⟨p, hp, hf⟩ := expFluctuations_finite hiid hrfv
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  refine ⟨4 * p, by positivity, ?_⟩
  intro μ g l m l' m' β q h h' hS hg hg₀ hμ hμ' hβ hq hs
  exact hf.cost h h' hS hg hg₀ (measurable_excessLoss_finite Q w₀ hM)
    (fun w hw => (hn w hw).1) hμ hμ' (measurable_empirical_finite hiid w₀ hM) hβ hq hs

/-- At the ordinary temperature this applies directly to the sample
posterior with uncentered product likelihood, including misspecified models. -/
theorem samplePosteriorCost_moments
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : μ S ≠ ⊤) (hf' : weightedPrior μ g S ≠ ⊤) :
    ∃ q > (0 : ℝ), HasLogMomentRate P (samplePosteriorCost μ S g M Xs)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) q := by
  obtain ⟨t, ht, he⟩ := finite_cost_moments hiid hM hrfv
  refine ⟨t / 2, half_pos ht, ?_⟩
  have hcost := he h h' hS hg hg₀ hf hf' zero_lt_one (half_pos ht) (by linarith)
  simp only [one_mul] at hcost
  refine hcost.congr ?_ EventuallyEq.rfl
  filter_upwards [samplePosteriorCost_ae (μ := μ) (g := g) hiid hS h₀ hsupp] with n hn
  exact hn.symm

/-- Sufficiently warm posteriors attain the arithmetic mean rate under
the same two volume hypotheses. -/
theorem finite_warm_mean
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : μ S ≠ ⊤) (hf' : weightedPrior μ g S ≠ ⊤) :
    ∃ t > (0 : ℝ), ∀ β ∈ Set.Ioo (0 : ℝ) t,
      (fun n : ℕ => ∫ ω, gibbsCost μ S g
        (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω) (β * n) ∂P) =Θ[atTop]
        (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) := by
  obtain ⟨t, ht, he⟩ := finite_cost_moments hiid hM hrfv
  exact ⟨t, ht, fun β hβ =>
    (he h h' hS hg hg₀ hf hf' hβ.1 zero_lt_one (by simpa using hβ.2)).mean_order le_rfl⟩

/-- At the ordinary temperature, moments both inside and outside the
sample posterior attain their power rates. RFV supplies boundedness of
the excess loss as well as the exponential fluctuation bound. -/
theorem samplePosteriorCost_loss_moments
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    let K := excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀
    (fun n => ∫ ω, samplePosteriorCost μ S (fun w => K w ^ r) M Xs n ω ^ s ∂P) =Θ[atTop]
      (fun n => (n : ℝ) ^ (-(r * s))) := by
  intro K
  obtain ⟨_, _, he⟩ := expFluctuations_finite hiid hrfv
  obtain ⟨_, _, hb⟩ := rfv_loss_bounds hrfv
  have ht := he.loss_moments h hl hS hμ (measurable_excessLoss_finite Q w₀ hM)
    hb (measurable_empirical_finite hiid w₀ hM) zero_lt_one hr hs
  simp only [one_mul] at ht
  refine ht.symm.trans_eventuallyEq ?_ |>.symm
  filter_upwards [samplePosteriorCost_ae (μ := μ) (g := fun w => K w ^ r) hiid hS h₀ hsupp]
    with n hn
  exact integral_congr_ae (hn.symm.mono fun _ e => congrArg (· ^ s) e)

/-- No positivity of the learning coefficient is needed for the
upper tail. The posterior draw and the data use the same record. -/
theorem samplePosteriorCost_loss_tail
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) :
    let K := excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ z : ℝ,
      (∫ ω, samplePosteriorCost μ S ({w | z ≤ n * K w}.indicator (fun _ => 1)) M Xs n ω ∂P) ≤
        A * Real.exp (-(c * z)) := by
  intro K
  obtain ⟨_, _, he⟩ := expFluctuations_finite hiid hrfv
  obtain ⟨_, _, hb⟩ := rfv_loss_bounds hrfv
  obtain ⟨c, hc, A, hA, ht⟩ := he.loss_tail h hS hμ (measurable_excessLoss_finite Q w₀ hM)
    (fun w hw => (hb w hw).1) (measurable_empirical_finite hiid w₀ hM) zero_lt_one
  have hx : ∀ᵐ ω ∂P, ∀ i, Q (Xs i ω) ≠ 0 :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae (ae_support Q)
  refine ⟨c, hc, A, hA, ?_⟩
  filter_upwards [ht, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  intro z
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (hn z)
  filter_upwards [hx] with ω hω
  rw [one_mul]
  exact samplePosteriorCost_eq_gibbsCost hS h₀ hsupp hn' hω

end Rati.SLT
