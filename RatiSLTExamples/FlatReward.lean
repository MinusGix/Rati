/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointDecisions

/-! # A flat reward prior with a neutral immediate preference

Every finite record leaves the mean reward at zero. Even a perfectly
known product signal could not select a sign under this symmetric prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Filter Set ProductModel ProductModel.Edge SignRule
open scoped ENNReal Topology

variable {μ : Measure ℝ} {u r a b c ε t : ℝ} {g : ℝ → ℝ}
  {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {W : ℕ → ℝ → ℝ}
open ProbabilityTheory ScaleIdentity

def flatReward (r : ℝ) := ProbabilityTheory.cond volume (Icc (-r) r)

instance (r : ℝ) : NullSingletonClass (flatReward r) := by
  refine ⟨fun x => ?_⟩
  rw [flatReward, cond_apply measurableSet_Icc,
    measure_mono_null inter_subset_right (measure_singleton _), mul_zero]

theorem flat_probability (hr : 0 < r) : IsProbabilityMeasure (flatReward r) :=
  cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc, ENNReal.ofReal_ne_zero_iff]; linarith only [hr])
    measure_Icc_lt_top.ne

theorem flat_mem (r : ℝ) : ∀ᵐ x ∂flatReward r, x ∈ Icc (-r) r :=
  ae_cond_of_forall_mem measurableSet_Icc fun _ h => h

theorem flat_support (hr : 0 < r) : (flatReward r).support = Icc (-r) r := by
  refine Set.Subset.antisymm
    (Measure.support_subset_of_isClosed isClosed_Icc (flat_mem r)) ?_
  rw [← closure_Ioo (neg_lt_self hr).ne]
  refine closure_minimal ?_ Measure.isClosed_support
  intro x hx
  refine (Measure.mem_support_iff_forall x).mpr fun s hs => ?_
  rw [flatReward, cond_apply measurableSet_Icc]
  have hv : x ∈ (volume : Measure ℝ).support := by rw [Measure.support_eq_univ]; trivial
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr measure_Icc_lt_top.ne)
    ((Measure.mem_support_iff_forall x).mp hv _
      (inter_mem (Icc_mem_nhds hx.1 hx.2) hs)).ne'

theorem flat_normalized (hr : r ∈ Ioc (0 : ℝ) 1) :
    flatReward r ProductModel.unitInterval = 1 := by
  let _ := flat_probability hr.1
  exact (mem_ae_iff_prob_eq_one measurableSet_Icc).mp
    ((flat_mem r).mono fun _ hx => Icc_subset_Icc (neg_le_neg hr.2) hr.2 hx)

theorem flat_radius (hr : r ∈ Ioc (0 : ℝ) 1) : priorRadius (flatReward r) = r := by
  let _ := flat_probability hr.1
  have hm := (flat_normalized hr).trans_ne one_ne_zero
  have hh : ∀ᵐ x ∂flatReward r, x ∈ ProductModel.unitInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr (flat_normalized hr)
  have hs : ((flatReward r).restrict ProductModel.unitInterval).support = Icc (-r) r := by
    rw [Measure.restrict_eq_self_of_ae_mem hh, flat_support hr.1]
  obtain ⟨x, hx, he⟩ := (reward_compact hm).attains continuous_abs
  rw [hs] at hx
  have hle := (reward_compact hm).le_max continuous_abs
    (x := r) (by rw [hs]; exact right_mem_Icc.mpr (neg_le_self hr.1.le))
  rw [abs_of_pos hr.1] at hle
  exact he.symm.trans_le (abs_le.mpr hx) |>.antisymm hle

theorem flat_neutral (hr : r ∈ Ioc (0 : ℝ) 1)
    (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.latentReport X ω (flatReward r) id n = 0 := by
  let _ := flat_probability hr.1
  let F := H.signalLikelihood X n ω
  have hh : ∀ᵐ x ∂flatReward r, x ∈ ProductModel.unitInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr (flat_normalized hr)
  have ht := intervalIntegral.integral_comp_neg (a := -r) (b := r)
    (fun x => x * slice F x)
  simp only [slice_even, neg_mul, intervalIntegral.integral_neg, neg_neg] at ht
  have hz : (∫ x in (-r)..r, x * slice F x) = 0 := by linarith only [ht]
  have he : (∫ x in ProductModel.unitInterval, id x * slice F x ∂flatReward r) = 0 := by
    rw [Measure.restrict_eq_self_of_ae_mem hh, flatReward, ProbabilityTheory.cond,
      integral_smul_measure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (neg_le_self hr.1.le)]
    simp only [id_eq, hz, smul_zero]
  rw [latentReport, posteriorMean, he, zero_div]

theorem flat_gradual_perturbation (hr : r ∈ Ioc (0 : ℝ) 1) (he : 0 < ε)
    (W : ℕ → ℝ → ℝ) :
    ∃ D : EndpointPrior (flatReward r) W, D.Gradual ∧
      let ν := D.rule.prior (flatReward r)
      IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν.support = Icc (-r) r ∧
        (∀ s : Set ℝ, MeasurableSet s → |ν.real s - (flatReward r).real s| < ε) ∧
        magnitudeLaw ν = magnitudeLaw (flatReward r) ∧
        ∀ (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ),
          H.latentReport X ω (flatReward r) id n = 0 ∧
          H.latentLoss X ω ν n = H.latentLoss X ω (flatReward r) n := by
  let _ := flat_probability hr.1
  have hμ := flat_normalized hr
  obtain ⟨D, hg, hd⟩ := EndpointPrior.near_gradual hμ
    (by rw [inter_comm]; exact edge_null _ _) he W
  refine ⟨D, hg, inferInstance, inferInstance, ?_, hd, D.rule.magnitude _, fun H X ω n =>
    ⟨flat_neutral hr H X ω n, latentLoss_of_magnitude (D.rule.magnitude _) H X ω n⟩⟩
  let ν := D.rule.prior (flatReward r)
  have hh : ∀ᵐ x ∂ν, x ∈ ProductModel.unitInterval :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr ((D.rule.normalized _).trans hμ)
  have ht := (reward_compact ((D.rule.normalized _).trans_ne
    (hμ.trans_ne one_ne_zero))).ae_le continuous_abs
  change ∀ᵐ x ∂ν.restrict ProductModel.unitInterval, |x| ≤ priorRadius ν at ht
  have hv : priorRadius ν = r := (D.rule.radius (hμ.trans_ne one_ne_zero)).trans (flat_radius hr)
  rw [Measure.restrict_eq_self_of_ae_mem hh, hv] at ht
  refine Set.Subset.antisymm ?_ ((flat_support hr.1).symm.subset.trans (D.support _))
  exact Measure.support_subset_of_isClosed isClosed_Icc (ht.mono fun _ hx => abs_le.mp hx)

theorem flat_perturbation (hr : r ∈ Ioc (0 : ℝ) 1) (he : 0 < ε)
    (W : ℕ → ℝ → ℝ) :
    ∃ D : EndpointPrior (flatReward r) W,
      let ν := D.rule.prior (flatReward r)
      IsProbabilityMeasure ν ∧ NullSingletonClass ν ∧ ν.support = Icc (-r) r ∧
        (∀ s : Set ℝ, MeasurableSet s → |ν.real s - (flatReward r).real s| < ε) ∧
        magnitudeLaw ν = magnitudeLaw (flatReward r) ∧
        ∀ (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ),
          H.latentReport X ω (flatReward r) id n = 0 ∧
          H.latentLoss X ω ν n = H.latentLoss X ω (flatReward r) n := by
  obtain ⟨D, _, hd⟩ := flat_gradual_perturbation (Ω := Ω) hr he W
  exact ⟨D, hd⟩

end Rati.SLT.DiscountProbe.ProbePlan
