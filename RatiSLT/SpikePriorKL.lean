/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikePriorRatio

/-! # Relative entropy for a common spike and slab

When the slab gives no mass to the spike, all the information
distinguishing the priors is in the probability of the spike.
The first mixing weight may be either endpoint.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W : Type*} [MeasurableSpace W] [MeasurableSingletonClass W]
    {x : W} {σ : ProbabilityMeasure W} {p q : unitInterval}

omit [MeasurableSingletonClass W] in
theorem spike_log_slab (hx : (σ : Measure W) {x} = 0) (p q : unitInterval) :
    (fun w => log (spikeRatio x p q w).toReal) =ᵐ[(σ : Measure W)]
      fun _ => log ((1 - p.val) / (1 - q.val)) := by
  filter_upwards [spikeRatio_ae hx p q] with w hw
  simp only [hw, ENNReal.toReal_ofReal
    (div_nonneg (sub_nonneg.mpr p.property.2) (sub_nonneg.mpr q.property.2))]

theorem spike_kl_finite (hx : (σ : Measure W) {x} = 0) (p : unitInterval)
    (hq : q.val ∈ Ioo (0 : ℝ) 1) :
    InformationTheory.klDiv (spikeSlab x p σ : Measure W) (spikeSlab x q σ : Measure W) ≠ ∞ := by
  refine InformationTheory.klDiv_ne_top_iff.mpr ⟨spike_ac hx p hq, ?_⟩
  refine Integrable.congr ?_ (spike_llr hx p hq).symm
  have hd : Integrable (fun w => log (spikeRatio x p q w).toReal) (Measure.dirac x) :=
    integrable_dirac (by simp)
  have hi := (integrable_const _).congr (spike_log_slab hx p q).symm
  exact (hd.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hi.smul_measure ENNReal.ofReal_ne_top)

theorem spike_kl (hx : (σ : Measure W) {x} = 0) (p : unitInterval)
    (hq : q.val ∈ Ioo (0 : ℝ) 1) :
    (InformationTheory.klDiv (spikeSlab x p σ : Measure W) (spikeSlab x q σ : Measure W)).toReal =
      p.val * log (p.val / q.val) + (1 - p.val) * log ((1 - p.val) / (1 - q.val)) := by
  rw [InformationTheory.toReal_klDiv_of_measure_eq (spike_ac hx p hq) (by simp),
    integral_congr_ae (spike_llr hx p hq)]
  have hi := (integrable_const _).congr (spike_log_slab hx p q).symm
  change (∫ w, log (spikeRatio x p q w).toReal ∂(ENNReal.ofReal p.val • Measure.dirac x +
    ENNReal.ofReal (1 - p.val) • (σ : Measure W))) = _
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2),
    integral_congr_ae (spike_log_slab hx p q)]
  simp [spikeRatio, ENNReal.toReal_ofReal (div_nonneg p.property.1 hq.1.le)]

theorem spike_kl_sum (hx : (σ : Measure W) {x} = 0) (hp : p.val ∈ Ioo (0 : ℝ) 1)
    (hq : q.val ∈ Ioo (0 : ℝ) 1) :
    (InformationTheory.klDiv (spikeSlab x p σ : Measure W) (spikeSlab x q σ : Measure W)).toReal +
    (InformationTheory.klDiv (spikeSlab x q σ : Measure W) (spikeSlab x p σ : Measure W)).toReal =
      (p.val - q.val) * (log (p.val / (1 - p.val)) - log (q.val / (1 - q.val))) := by
  have h := (sub_pos.mpr hp.2).ne'
  have h' := (sub_pos.mpr hq.2).ne'
  rw [spike_kl hx p hq, spike_kl hx q hp, log_div hp.1.ne' h, log_div hq.1.ne' h',
    log_div hp.1.ne' hq.1.ne', log_div h h', log_div hq.1.ne' hp.1.ne', log_div h' h]
  ring

end Rati.SLT.LawFamily
