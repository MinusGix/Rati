/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExceptionalRadii
import RatiSLT.MomentEnvelope

/-! # Limits for continuous reward payoffs

At finite information and at zero signal every continuous report
settles. At an interior signal magnitude, the determinant of the
edge response tests convergence. The payoff need not be normalized.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Filter Set ProductModel ProductModel.Edge ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {u r a b c ε t : ℝ} {g : ℝ → ℝ}
  {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {W : ℕ → ℝ → ℝ}
variable {z : ℝ}

/-- Convergence to some finite value along the given history. -/
def Settles (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (μ : Measure ℝ) (g : ℝ → ℝ) :=
  ∃ c, Tendsto (H.latentReport X ω μ g) atTop (𝓝 c)

theorem normalize_payoff (hg : Continuous g) : ∃ k > (0 : ℝ), ∃ f : ℝ → ℝ,
    Continuous f ∧ (∀ x ∈ ProductModel.unitInterval, |f x| ≤ 1) ∧ g = fun x => k * f x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hg.abs.continuousOn
    (f := fun x => |g x|)
  let k := max M 1
  have hk : 0 < k := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨k, hk, fun x => g x / k, hg.div_const k, fun x hx => ?_, funext fun x => ?_⟩
  · rw [abs_div, abs_of_pos hk, div_le_one hk]
    exact (hM (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  exact (mul_div_cancel₀ _ hk.ne').symm

theorem settles_scale (hk : 0 < a) :
    H.Settles X ω μ (fun x => a * g x) ↔ H.Settles X ω μ g := by
  have he : H.latentReport X ω μ (fun x => a * g x) =
      fun n => a * H.latentReport X ω μ g n := funext fun _ => posteriorMean_const_mul _ _ _ _ _
  rw [Settles, he, Settles]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / a, (hc.div_const a).congr fun n => ?_⟩
    exact mul_div_cancel_left₀ _ hk.ne'
  rintro ⟨c, hc⟩
  exact ⟨a * c, hc.const_mul _⟩

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
include hμ

theorem latent_evidence (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    0 < ∫ x in ProductModel.unitInterval, slice (H.signalLikelihood X n ω) x ∂μ := by
  have hc : Continuous (H.signalLikelihood X n ω) := continuous_likelihood _ _
  have hp := slice_positive hc (likelihood_pos _ _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x => (hp x).le)
    (continuous_slice hc).integrableOn_Icc]
  have he : Function.support (slice (H.signalLikelihood X n ω)) = univ :=
    Set.eq_univ_of_forall fun x => (hp x).ne'
  simpa only [he, univ_inter, pos_iff_ne_zero] using hμ

theorem latent_affine (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (hg : Continuous g) (a b : ℝ) (n : ℕ) :
    H.latentReport X ω μ (fun x => a * g x + b) n = a * H.latentReport X ω μ g n + b := by
  let F := slice (H.signalLikelihood X n ω)
  have hc : Continuous F := continuous_slice (continuous_likelihood _ _)
  have hi : IntegrableOn (fun x => g x * F x) ProductModel.unitInterval μ :=
    (hg.mul hc).integrableOn_Icc
  have he := latent_evidence hμ H X ω n
  change posteriorMean μ ProductModel.unitInterval (fun x => a * g x + b) F =
    a * posteriorMean μ ProductModel.unitInterval g F + b
  change 0 < ∫ x in ProductModel.unitInterval, F x ∂μ at he
  simp only [posteriorMean, add_mul, mul_assoc]
  rw [integral_add (hi.const_mul a) (hc.integrableOn_Icc.const_mul b),
    integral_const_mul, integral_const_mul]
  field_simp

theorem FinitePath.continuous_settles (hf : H.FinitePath u X ω z)
    (hu : |u| ≤ 1) (hg : Continuous g) : H.Settles X ω μ g := by
  obtain ⟨k, hk, f, h₁, h₂, rfl⟩ := normalize_payoff hg
  rw [settles_scale hk]
  let G x := (1 / 2 : ℝ) * f x + 1 / 2
  have hc : Continuous G := by unfold G; fun_prop
  have hh := hf.posterior_limit hu (measurableSet_Icc.prod measurableSet_Icc)
    (joint_finite μ) (joint_pos hμ) (g := fun w => G w.1) (by fun_prop)
    (fun _ hw => show G _ ∈ Icc (0 : ℝ) 1 by
      obtain ⟨hl, hu⟩ := abs_le.mp (h₂ _ hw.1)
      unfold G
      constructor <;> linarith only [hl, hu]) (by fun_prop) reward_signal_mem
  refine ⟨_, ((hh.const_mul 2).sub_const 1).congr fun n => ?_⟩
  rw [posterior_slice μ hc (F := H.signalLikelihood X n ω) (continuous_likelihood _ _)]
  change 2 * H.latentReport X ω μ G n - 1 = _
  rw [show G = fun x => (1 / 2 : ℝ) * f x + 1 / 2 from rfl, latent_affine hμ H X ω h₁]
  ring

theorem Typical.continuous_settles (h : H.Typical X ω) (hg : Continuous g) :
    H.Settles X ω μ g := by
  by_cases hi : inverseMass μ = ∞
  · exact ⟨_, h.approx.latent_continuous hμ hi hg⟩
  obtain ⟨k, hk, f, h₁, h₂, rfl⟩ := normalize_payoff hg
  rw [settles_scale hk]
  refine ⟨posteriorMean μ ProductModel.unitInterval f reciprocalWeight,
    Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [h.uniform_tilt hμ hi (-1) 1 he] with n hn
  rw [Real.dist_eq]
  exact hn f h₁.measurable (fun x hx => abs_le.mp (h₂ x hx))

omit [IsFiniteMeasure μ] hμ in
theorem determinant_scale (μ : Measure ℝ) (r a : ℝ) (g : ℝ → ℝ) :
    determinant μ r (fun x => a * g x) = a * determinant μ r g := by
  simp only [determinant, edgeValue, outerValue, mul_assoc, integral_const_mul]
  ring

omit [IsFiniteMeasure μ] hμ in
theorem diffuse_determinant (μ : Measure ℝ) [NullSingletonClass μ] (r : ℝ) (g : ℝ → ℝ) :
    determinant μ r g = 0 := by
  have hh : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, x ∉ edge r := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq, Measure.restrict_apply (edge_measurable r)]
      using edge_null μ r
  have he : edgeValue μ r g = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hh] with x hx
    rw [edgeWeight, indicator_of_notMem hx, mul_zero, Pi.zero_apply]
  simp [determinant, he, edgeMass_eq, measureReal_def,
    inter_comm ProductModel.unitInterval, edge_null]

theorem NormalSignal.interior_settles_iff (h : H.NormalSignal u X ω)
    (hn : u ≠ 0) (hr : |u| < priorRadius μ) (hg : Continuous g) :
    H.Settles X ω μ g ↔ determinant μ |u| g = 0 := by
  obtain ⟨k, hk, f, h₁, h₂, rfl⟩ := normalize_payoff hg
  rw [settles_scale hk, determinant_scale, mul_eq_zero, or_iff_right hk.ne']
  have hu := hr.trans_le (priorRadius_mem hμ).2
  have ho := (outer_radius_iff hμ (abs_pos.mpr hn)).mpr hr
  have he := h.reward_limit_iff hu hn ho h₁.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono h₂)
  exact ⟨fun ⟨c, hc⟩ => ((he c).mp hc).1, fun hd => ⟨_, (he _).mpr ⟨hd, rfl⟩⟩⟩

end Rati.SLT.DiscountProbe.ProbePlan
