/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikePosterior

/-! # Density of the alternative part of the averaged posterior

Average with respect to data from the atom. The resulting alternative
measure has density at most one with respect to the alternative prior
in units of the atom's mass. We will locate the region where this
density is close to one.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}
open scoped Topology

def kernel (μ : Measure W) (S : Set W) (L : W → ℝ) (w : W) :=
  L w / (1 + ∫ v in S, L v ∂μ)

def density (P : Measure Ω) (μ : Measure W) (S : Set W) (F : Ω → W → ℝ) (w : W) :=
  ∫ ω, kernel μ S (F ω) w ∂P

namespace Experiment

theorem kernel_mem (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (μ : Measure W) (ω : Ω) {w : W} (hw : w ∈ S) :
    kernel μ S (F ω) w ∈ Icc 0 (F ω w) := by
  have hp := h.nonneg ω w hw
  have hq := setIntegral_nonneg (μ := μ) hS (h.nonneg ω)
  exact ⟨div_nonneg hp (by positivity), div_le_self hp (le_add_of_nonneg_right hq)⟩

theorem measurable_kernel (h : Experiment P S K t c C p M F D) (hμ : μ S ≠ ⊤) :
    Measurable fun z : Ω × W => kernel μ S (F z.1) z.2 :=
  h.joint.div (measurable_const.add ((measurable_evidence hμ h.joint).comp measurable_fst))

theorem integrable_kernel (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) {w : W} (hw : w ∈ S) :
    Integrable (fun ω => kernel μ S (F ω) w) P := by
  refine (h.mean w hw).1.mono'
    (((h.measurable_kernel hμ).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.kernel_mem hS μ ω hw).1]
  exact (h.kernel_mem hS μ ω hw).2

theorem density_mem (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) {w : W} (hw : w ∈ S) :
    density P μ S F w ∈ Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun ω => (h.kernel_mem hS μ ω hw).1,
    (integral_mono (h.integrable_kernel hS hμ hw) (h.mean w hw).1
      (fun ω => (h.kernel_mem hS μ ω hw).2)).trans_eq (h.mean w hw).2⟩

variable [IsProbabilityMeasure P]

theorem kernel_prod (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hA : MeasurableSet A)
    (ha : A ⊆ S) (hν : ν A ≠ ⊤) :
    Integrable (Function.uncurry fun ω => kernel μ S (F ω)) (P.prod (ν.restrict A)) := by
  let : IsFiniteMeasure (ν.restrict A) := ⟨by simpa using hν.lt_top⟩
  refine (h.total hA ha hν).mono' (h.measurable_kernel hμ).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hA)] with z hz
  obtain ⟨hl, hu⟩ := h.kernel_mem hS μ z.1 (ha hz)
  exact (Real.norm_of_nonneg hl).trans_le hu

theorem integrable_density (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤) :
    IntegrableOn (density P μ S F) S ν := by
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν.lt_top⟩
  exact (h.kernel_prod hS hμ hS Subset.rfl hν).integral_prod_right

theorem mean_eq (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤) :
    (∫ ω, cost μ ν S (F ω) ∂P) = ∫ w in S, density P μ S F w ∂ν := by
  let : IsFiniteMeasure (ν.restrict S) := ⟨by simpa using hν.lt_top⟩
  unfold density
  rw [← integral_integral_swap (h.kernel_prod hS hμ hS Subset.rfl hν)]
  simp only [kernel, cost, integral_div]

theorem density_region (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hA : MeasurableSet A)
    (ha : A ⊆ S) (hν : ν A ≠ ⊤) {G : Set Ω} (hg : MeasurableSet G)
    {ε B : ℝ} (he : ∀ w ∈ A, (∫ ω in G, F ω w ∂P) ≤ ε)
    (hb : ∀ᵐ ω ∂P, (∫ w in A, kernel μ S (F ω) w ∂ν) ≤ B) :
    (∫ w in A, density P μ S F w ∂ν) ≤ ν.real A * ε + P.real Gᶜ * B := by
  let : IsFiniteMeasure (ν.restrict A) := ⟨by simpa using hν.lt_top⟩
  have hi := h.kernel_prod hS hμ hA ha hν
  have hj := h.product (B := G) hA ha hν
  have hi' : Integrable (fun ω => ∫ w in A, kernel μ S (F ω) w ∂ν) P := hi.integral_prod_left
  have hj' : Integrable (fun ω => ∫ w in A, F ω w ∂ν) (P.restrict G) := hj.integral_prod_left
  unfold density
  rw [← integral_integral_swap hi, ← integral_add_compl hg hi']
  apply add_le_add
  · refine (integral_mono_ae hi'.restrict hj' ?_).trans ?_
    · filter_upwards [ae_restrict_of_ae hi.prod_right_ae, hj.prod_right_ae] with ω hω hω'
      exact setIntegral_mono_on hω hω' hA fun w hw => (h.kernel_mem hS μ ω (ha hw)).2
    · rw [integral_integral_swap hj]
      refine (setIntegral_mono_on hj.integral_prod_right (integrable_const _) hA he).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul]
  · exact (integral_mono_ae hi'.restrict (integrable_const B)
      (ae_restrict_of_ae hb)).trans_eq (by rw [setIntegral_const, smul_eq_mul])

/-- A local bound on decision cost controls *every* record in the
exceptional set, even with a large likelihood maximum. -/
theorem kernel_region (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hA : MeasurableSet A)
    (ha : A ⊆ S) {g : W → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ w ∈ A, 0 ≤ g w ∧ g w ≤ B) :
    ∀ᵐ ω ∂P, (∫ w in A, kernel μ S (F ω) w ∂weightedPrior μ g) ≤ B := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  filter_upwards [(h.kernel_prod hS hμ hS Subset.rfl hμ).prod_right_ae] with ω hi
  have hin : IntegrableOn (kernel μ S (F ω)) A μ := IntegrableOn.mono_set hi ha
  have hh := hin.const_mul B
  have hu : (∫ w in A, kernel μ S (F ω) w ∂μ) ≤ 1 := by
    refine (setIntegral_mono_set hi ((ae_restrict_mem hS).mono
      (fun w hw => (h.kernel_mem hS μ ω hw).1)) (ae_of_all _ fun _ => @ha _)).trans ?_
    change (∫ w in S, kernel μ S (F ω) w ∂μ) ≤ 1
    unfold kernel
    rw [integral_div]
    exact (cost_self_mem hS (h.nonneg ω)).2
  unfold weightedPrior
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hA]
  refine (integral_mono_of_nonneg ?_ hh ?_).trans ?_
  · filter_upwards [ae_restrict_mem hA] with w hw
    exact mul_nonneg ENNReal.toReal_nonneg (h.kernel_mem hS μ ω (ha hw)).1
  · filter_upwards [ae_restrict_mem hA] with w hw
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hb w hw).1]
    exact mul_le_mul_of_nonneg_right (hb w hw).2 (h.kernel_mem hS μ ω (ha hw)).1
  · rw [integral_const_mul]
    exact mul_le_of_le_one_right hB hu

end Experiment
end Rati.SLT.Spike
