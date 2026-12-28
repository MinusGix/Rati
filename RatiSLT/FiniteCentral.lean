/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CentralMoments
import RatiSLT.FiniteMoments

/-! # The unit central exponent for finite observations

At a true reference each one-step likelihood ratio has mean at most
one. This gives the arithmetic rate at every warm temperature and every
moment strictly below one at the ordinary temperature. Models putting
positive mass outside the data support are allowed.
-/

noncomputable section
namespace Rati.SLT
open Rati.Learning SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  [Fintype X] [MeasurableSingletonClass X] {d : ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {Q : ProbDist X ℝ}
  {w₀ : Fin d → ℝ} {M : (Fin d → ℝ) → ProbDist X ℝ}
  {S : Set (Fin d → ℝ)} {μ : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
  {l m l' m' η β q : ℝ}

theorem centralCondition_one_iff (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w)) :
    CentralCondition Q.toPMF.toMeasure S (logDensityRatio (fun v => (M v).prob) w₀) 1 ↔
      ∀ w ∈ S, Q.expect (fun x => M w x / M w₀ x) ≤ 1 := by
  have he (w : Fin d → ℝ) (hw : w ∈ S) :
      (∫ x, Real.exp (1 * -logDensityRatio (fun v => (M v).prob) w₀ x w)
        ∂Q.toPMF.toMeasure) = Q.expect (fun x => M w x / M w₀ x) := by
    rw [← ProbDist.integral_toPMF]
    refine integral_congr_ae ?_
    filter_upwards [ae_support Q] with x hx
    have hx' := lt_of_le_of_ne (Q.nonneg x) hx.symm
    rw [one_mul, Real.exp_neg, logDensityRatio, Real.exp_log
      (div_pos (h₀.pos_of_pos hx') ((hsupp w hw).pos_of_pos hx')), inv_div]
  exact ⟨fun h w hw => (he w hw).symm.trans_le (h w hw).2,
    fun h w hw => ⟨Integrable.of_finite, (he w hw).trans_le (h w hw)⟩⟩

theorem centralCondition_realizable (hsupp : ∀ w ∈ S, AbsCont (M w₀) (M w)) :
    CentralCondition (M w₀).toPMF.toMeasure S
      (logDensityRatio (fun v => (M v).prob) w₀) 1 := by
  rw [centralCondition_one_iff (AbsCont.refl _) hsupp]
  intro w hw
  refine le_trans ?_ (M w).sum_eq_one.le
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : M w₀ x = 0
  · simp [hx, (M w).nonneg]
  exact (mul_div_cancel₀ _ hx).le

theorem linearScores_finite (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S) :
    ∃ p, HasLinearScores X P S (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀)
      (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs) p := by
  obtain ⟨_, hC, z, a, hz, ha, hrep⟩ := finite_features hrfv
  obtain ⟨_, hb, hs⟩ := subgaussian_finite hz
  exact ⟨_, linearScores_of_features (f := logDensityRatio (fun v => (M v).prob) w₀)
    hiid hC hb (fun _ => measurable_of_finite _) hs ha hrep⟩

/-- Any central exponent η gives all log moments q with q β < η,
even for a misspecified reference. -/
theorem finite_central_moments (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (hc : CentralCondition Q.toPMF.toMeasure S (logDensityRatio (fun v => (M v).prob) w₀) η)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : μ S ≠ ⊤) (hf' : weightedPrior μ g S ≠ ⊤)
    (hβ : 0 < β) (hq : 0 < q) (hs : q * β < η) :
    HasLogMomentRate P (fun n ω => gibbsCost μ S g
      (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω) (β * n))
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) q := by
  obtain ⟨_, hl⟩ := linearScores_finite hiid hrfv
  obtain ⟨_, _, hn⟩ := rfv_loss_bounds hrfv
  exact hl.cost (hc.iid hiid fun _ _ => measurable_of_finite _) h h' hS hg hg₀
    (measurable_excessLoss_finite Q w₀ hM) (fun w hw => (hn w hw).1) hf hf'
    (measurable_empirical_finite hiid w₀ hM) hβ hq hs

/-- Ordinary Bayes at a true reference. Every absolute fractional power
of the normalized cost and its inverse has bounded expectation. -/
theorem realizable_sample_moments
    (hiid : IsIIDSample (M w₀).toPMF.toMeasure Xs P)
    (hsupp : ∀ w ∈ S, AbsCont (M w₀) (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (h : HasLLCExponentsOn μ S
      (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : μ S ≠ ⊤) (hf' : weightedPrior μ g S ≠ ⊤)
    (hq : 0 < q) (hq' : q < 1) :
    HasLogMomentRate P (samplePosteriorCost μ S g M Xs)
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) q := by
  have ht := finite_central_moments hiid hM hrfv (centralCondition_realizable hsupp)
    h h' hS hg hg₀ hf hf' zero_lt_one hq (by rwa [mul_one])
  simp only [one_mul] at ht
  refine ht.congr ?_ EventuallyEq.rfl
  filter_upwards [samplePosteriorCost_ae (μ := μ) (g := g) hiid hS
    (AbsCont.refl _) hsupp] with n hn
  exact hn.symm

/-- Sufficient for the arithmetic rate under correct specification,
uniform in the choice of model in the sense that the cutoff is always 1. -/
theorem realizable_warm_mean
    (hiid : IsIIDSample (M w₀).toPMF.toMeasure Xs P)
    (hsupp : ∀ w ∈ S, AbsCont (M w₀) (M w))
    (hM : ∀ x, Measurable fun w => M w x)
    (hrfv : RelativelyFiniteVariance (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀ S)
    (h : HasLLCExponentsOn μ S
      (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss (M w₀).toPMF.toMeasure (fun v => (M v).prob) w₀) l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : μ S ≠ ⊤) (hf' : weightedPrior μ g S ≠ ⊤)
    (hβ : 0 < β) (hβ' : β < 1) :
    (fun n : ℕ => ∫ ω, gibbsCost μ S g
      (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω) (β * n) ∂P) =Θ[atTop]
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) :=
  (finite_central_moments hiid hM hrfv (centralCondition_realizable hsupp)
    h h' hS hg hg₀ hf hf' hβ zero_lt_one (by rwa [one_mul])).mean_order le_rfl

end Rati.SLT
